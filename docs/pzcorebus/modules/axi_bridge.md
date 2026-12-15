# pzcorebus_axi_bridge

AXI4 と pzcorebus（メモリプロファイル）を相互に変換する簡易ブリッジです。AXI4 のインターフェースとパッケージは Veryl 標準ライブラリの `$std::axi4_if::<AXI_PKG>`、`$std::axi4_prototype`（実体は `$std::axi4_pkg::<...>`）、`$std::axi4_config` を使います。

| モジュール | 概要 |
|---|---|
| `pzcorebus_axi2corebus_simple_bridge` | AXI4 スレーブ → pzcorebus マスタ。AXI のリード・ライトを pzcorebus の READ / WRITE に変換する |
| `pzcorebus_corebus2axi_simple_bridge` | pzcorebus スレーブ → AXI4 マスタ。pzcorebus のコマンドを AXI の AR / AW / W に変換する |

## pzcorebus_axi2corebus_simple_bridge

AXI4 マスタからのアクセスを pzcorebus のリクエストに変換します。AR は READ、AW/W は posted の WRITE になります。B（ライトレスポンス）はブリッジが生成します。リードとライトのコマンドは、1 本の pzcorebus にまとめて出力します。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `AXI_PKG` | ジェネリクス | `$std::axi4_prototype` | なし | AXI4 の構成 |
| `COREBUS_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | pzcorebus の構成 |
| `MCMD_FIFO_DEPTH` | param | `u32` | `2` | リード系・ライト系それぞれの MCMD FIFO の段数 |
| `MDATA_FIFO_DEPTH` | param | `u32` | `2` | ライト系の MDATA FIFO の段数 |
| `SRESP_FIFO_DEPTH` | param | `u32` | `0` | リード系の SRESP FIFO の段数。0 で素通し |
| `BID_FIFO_DEPTH` | param | `u32` | `8` | B 待ちのライトの上限 |
| `SUPPORT_4BYTES_ACCESS` | param | `bbool` | `false` | 4 バイト単発アクセスの特別扱いを有効にする（後述） |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `axi_if` | modport `$std::axi4_if::<AXI_PKG>::slave` | － | AXI4 マスタを接続する側 |
| `corebus_if` | modport `pzcorebus_if::<COREBUS_PKG>::master` | － | pzcorebus スレーブを接続する側 |

### 前提条件

- AXI 側と pzcorebus 側のデータ幅は一致させてください。
- pzcorebus 側の ID 幅とアドレス幅は、AXI 側以上にしてください。
- MEMORY_H では、`unit_data_width = 32` にしてください。
- 排他アクセス（`axlock`）、FIXED / WRAP バースト、narrow transfer（4 バイト単発アクセスを除く）は使わないでください。
- CSR プロファイルには対応しません。

### 動作

#### チャネルの対応

| AXI | pzcorebus | 内容 |
|---|---|---|
| AR | MCMD（READ） | `mid = arid`、`maddr`・`mlength` は後述、`mparam = 0`、`minfo = 0` |
| R | SRESP | `rid = sid`、`rdata = sdata`、`rresp = serror ? SLVERR : OKAY`、`rlast = sresp_last[0]`、`ruser = 0` |
| AW | MCMD（WRITE） | `mid = awid`、`maddr`・`mlength` は後述、`mparam = 0`、`minfo = 0` |
| W | MDATA | `mdata = wdata`、`mdata_byteen = wstrb`、`mdata_last = wlast` |
| B | （ブリッジが生成） | `bid` は AW の受け付け順、`bresp = OKAY`、`buser = 0` |

- pzcorebus の SRESP はすべて R として返します。ライトは posted の WRITE しか出さないので、ライトに対する SRESP はありません。
- リードとライトの MCMD は、ラウンドロビンの調停で 1 本にまとめます。

#### アドレス・長さ・サイズ

- `maddr`：`axaddr` の下位 2 ビットを `2'b00` にしたもの（4 バイト単発アクセスでは `2'b01`、後述）。データ幅境界には揃えません。
- `mlength`：
  - MEMORY_L：`axlen + 1`（ビート数）。
  - MEMORY_H：32 ビットを 1 ユニットとして、`(axlen + 1) * (data_width / 32) - (axaddr のビート内の 32 ビット単位オフセット)`。先頭ビートがデータ幅境界から始まらない分を差し引きます。
- `axsize` は 4 バイト単発アクセスの判定にだけ使います。それ以外では、毎ビートがデータ幅いっぱいの転送であるものとして長さを計算します。データ幅より狭い転送（narrow transfer）は扱いません。
- `axburst` は参照しません（INCR として扱う）。`axcache`、`axprot`、`axlock`、`axqos`、`axregion`、`axuser`、`wuser` は無視します。
- 4 バイト単発アクセス（`SUPPORT_4BYTES_ACCESS = true` かつ `axlen = 0` かつ `axsize = BYTES_PER_TRANSFER_4`）：MEMORY_H では `mlength = 1`、`maddr` の下位 2 ビットを `2'b01` にします。MEMORY_L では `mlength` は通常どおり `axlen + 1` ですが、`maddr` の下位 2 ビットは同様に `2'b01` になります。`maddr[1:0] = 2'b01` は、`mlength` がバースト長しか扱えなかった頃に、4 バイト単発アクセスを示すために使っていたものの名残です。

#### ライトレスポンス（B）

- B を返していない AW が `BID_FIFO_DEPTH` 個になると、`awready = 0` にします。
- 最後のビートを受け付けたが B を返していないライトが `BID_FIFO_DEPTH` 個になると、`wready = 0` にします。
- B は、AW とライトデータの最後のビートの両方をブリッジが受け付けた時点で返せる状態になり、AW の受け付け順に返します。pzcorebus 側でライトが完了したかどうかは待ちません。
- pzcorebus 側のエラーはライトについては通知されません（posted WRITE のため）。

#### レイテンシ・バッファ

- リード系・ライト系の MCMD FIFO、ライト系の MDATA FIFO、リード系の SRESP FIFO（既定は素通し）を通ります。FIFO の動作は [fifo.md](fifo.md) を参照してください。
- 未完了のリードの数はブリッジでは制限しません。

#### 順序の保証

- R はpzcorebus の SRESP の順にそのまま返します。並べ替えはしません。

## pzcorebus_corebus2axi_simple_bridge

pzcorebus マスタからのリクエストを AXI4 マスタのアクセスに変換します。データ付きコマンドは AW/W、データなしコマンドは AR に出力します。R は pzcorebus の SRESP に変換し、B は受け取って破棄します。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `COREBUS_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | pzcorebus の構成 |
| `AXI_PKG` | ジェネリクス | `$std::axi4_prototype` | なし | AXI4 の構成 |
| `MAX_WRITE_REQUESTS` | param | `u32` | `2 ** 16 - 1` | B 待ちのライトとして数えられる最大数（`R_BLOCKING` の判定に使う。後述） |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `i_blocking_mode` | input | `logic<2>` | 発行の抑止モード（後述） |
| `i_awcache` | input | `AXI_PKG::wcache_t` | `awcache` に出力する値 |
| `i_awprot` | input | `AXI_PKG::proto_t` | `awprot` に出力する値 |
| `i_awlock` | input | `AXI_PKG::lock_t` | `awlock` に出力する値 |
| `i_awqos` | input | `AXI_PKG::qos_t` | `awqos` に出力する値 |
| `i_arcache` | input | `AXI_PKG::rcache_t` | `arcache` に出力する値 |
| `i_arprot` | input | `AXI_PKG::proto_t` | `arprot` に出力する値 |
| `i_arlock` | input | `AXI_PKG::lock_t` | `arlock` に出力する値 |
| `i_arqos` | input | `AXI_PKG::qos_t` | `arqos` に出力する値 |
| `corebus_if` | modport `pzcorebus_if::<COREBUS_PKG>::slave` | － | pzcorebus マスタを接続する側 |
| `axi_if` | modport `$std::axi4_if::<AXI_PKG>::master` | － | AXI4 スレーブを接続する側 |

### 前提条件

- AXI 側と pzcorebus 側のデータ幅は一致させてください。
- AXI 側の ID 幅とアドレス幅は、pzcorebus 側以上にしてください。
- コマンドは READ と WRITE だけを使ってください。WRITE_NP、ATOMIC、ATOMIC_NP、MESSAGE、MESSAGE_NP には対応しません。
- CSR プロファイルには対応しません。

### 動作

#### チャネルの対応

| pzcorebus | AXI | 内容 |
|---|---|---|
| MCMD（データ付き） | AW | `awid = mid`、`awaddr = maddr`、`awlen` は後述、`awsize` はデータ幅、`awburst = INCR`、`awcache/awprot/awlock/awqos` は入力ポートの値、`awregion = 0`、`awuser = 0` |
| MCMD（データなし） | AR | `arid = mid`、`araddr = maddr`、`arlen` は後述、`arsize` はデータ幅、`arburst = INCR`、`arcache/arprot/arlock/arqos` は入力ポートの値、`arregion = 0`、`aruser = 0` |
| MDATA | W | `wdata = mdata`、`wstrb = mdata_byteen`、`wlast = mdata_last`、`wuser = 0` |
| SRESP | R | `sid = rid`、`sresp = RESPONSE_WITH_DATA`、`serror = (rresp が SLVERR または DECERR)`、`sdata = rdata`、`sinfo = 0`、`sresp_uniten = '1`、`sresp_last = rlast ? '1 : '0` |
| － | B | `bready = 1` で常に受け取り、pzcorebus には何も返さない |

- `axsize` は `COREBUS_PKG::BUS_CONFIG.data_width` から決めます（8 ビット → `BYTES_PER_TRANSFER_1` … 512 ビット → `BYTES_PER_TRANSFER_64`、それ以外は `BYTES_PER_TRANSFER_128`）。
- `axlen` は pzcorebus のバーストのビート数から 1 を引いた値です。
- `rresp = EXOKAY` は `serror = 0` として扱います。
- `mparam`、`minfo` は AXI に伝えません。

#### ライトの転送条件

- W の転送は AW を待ちます。
- 同時に転送できる書き込みリクエストは 2 個までです（AW を出してから W の最後のビートを送り終えるまで。B の待ちは含みません）。

#### リクエストの抑止（`i_blocking_mode`）

`i_blocking_mode` で、上の条件に加えてリクエストの発行を止める条件を選べます。「B 待ちのライト」は、AW を出して B をまだ受け取っていないライトです。

| 値 | 名前 | ライトの追加の抑止 | リードの抑止 |
|---|---|---|---|
| `2'h1` | `RW_BLOCKING` | B 待ちのライトがある間 | B 待ちのライトがある間 |
| `2'h2` | `R_BLOCKING` | なし | B 待ちのライトがある間 |
| その他 | － | なし | なし |

- `RW_BLOCKING` では、ライトは 1 個ずつ、B を受け取ってから次を発行します。リードも、ライトの B を受け取るまで待ちます。
- `R_BLOCKING` では、B 待ちのライトを最大 `MAX_WRITE_REQUESTS` 個まで数えます。それを超えても AW は止めません。
- 抑止は MCMD の受け付けだけに効きます。R の受け付けは、常に `mresp_accept` に従います。

#### レイテンシ・順序

- ブリッジ内にバッファはなく、MCMD と AR/AW、MDATA と W、R と SRESP はそれぞれサイクルの遅れなしに接続されます。
- R の順序は AXI スレーブが返す順のままです。
