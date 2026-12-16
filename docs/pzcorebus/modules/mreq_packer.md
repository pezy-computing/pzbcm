# pzcorebus_mreq_packer

メモリバスのライトデータを SRAM ベースの FIFO にバースト単位でためてから下流に出すモジュール群です。ライトコマンドは、そのライトデータが最終ビートまでそろってから出力されるため、下流が上流のライトデータを待ち続けることはありません（下記「動作」の「レイテンシ・バッファ」）。

| モジュール | 概要 |
|---|---|
| `pzcorebus_mreq_packer` | コマンド用 FIFO と SRAM によるライトデータ用 FIFO を持ち、ライトデータがそろったライトコマンドだけを出す |

## pzcorebus_mreq_packer

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `BUS_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスパッケージ（両側共通） |
| `SRAM_PKG` | ジェネリクス | `pzbcm_sram_proto_pkg` | なし | MDATA FIFO の SRAM 設定。`WORDS` が MDATA FIFO の段数（ビート数）になる。`DATA_WIDTH` は `BUS_PKG::BUS_CONFIG.mdata_info.packed_width`（`mdata_last` + `data_width` + バイトイネーブル幅）と一致させる必要がある（一致しないとエラーになる） |
| `MCMD_DEPTH` | param | `u16` | `2` | MCMD FIFO の段数。1 以上にする |
| `SLAVE_SLICER` | param | `bit<2>` | `'0` | スレーブ側 `pzcorebus_slicer` の有効化。bit0：MCMD と MDATA、bit1：SRESP |
| `MASTER_SLICER` | param | `bit<2>` | `'0` | マスター側 `pzcorebus_slicer` の有効化。bit0：MCMD と MDATA、bit1：SRESP |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `i_clear` | input | `logic` | FIFO と内部状態のクリア |
| `o_empty` | output | `logic<2>` | bit0：MCMD FIFO が空、bit1：MDATA FIFO が完全に空 |
| `o_full` | output | `logic<2>` | bit0：MCMD FIFO が満杯、bit1：MDATA FIFO が完全に満杯 |
| `i_sram_config` | input | `SRAM_PKG::SRAM_CONFIG_TYPE` | SRAM への設定入力 |
| `slave_if` | `pzcorebus_if::<BUS_PKG>::slave` | - | 上流のマスターを接続する |
| `master_if` | `pzcorebus_if::<BUS_PKG>::master` | - | 下流のスレーブを接続する |

### 前提条件

- メモリプロファイルで使ってください。CSR には対応しません。
- `SRAM_PKG` の `DATA_WIDTH` は `BUS_PKG::BUS_CONFIG.mdata_info.packed_width`（`mdata_last` + `data_width` + バイトイネーブル幅）と一致させてください（一致しないとエラーになります）。
- `SRAM_PKG` はデュアルポートの SRAM（`SINGLE_PORT` が `false`）にしてください。シングルポートの SRAM では、書き込みの間は読み出しが止まるため、下流のライトデータが下記の間隔を超えて途切れることがあります。
- `MCMD_DEPTH` は 1 以上にしてください。
- MDATA FIFO の深さは、1 バースト分のライトデータ（最大 `max_burst_length` ビート）が入る深さにしてください。それ未満ではデータがそろわず止まります。

### 動作

**入出力**

- 入出力は同じ `BUS_PKG` で、信号の値は変えません。

**送出の規則**

- ライトデータは MDATA FIFO にためます。最終ビートまでそろったバーストの数を数えます。
- 先頭のコマンドがライトデータ付きで、そのライトデータが最終ビートまでそろっていれば、コマンドと 1 バースト分のライトデータを出します。コマンドとデータは別々のサイクルで受け付けられてもかまいません。
- 上記のライト送出中（コマンド受付済みでデータ送出中を含む）は、次のコマンドを出しません。ただし `MASTER_SLICER[0]` が 1 のときは、スライサのコマンドとデータのレジスタが別々なため、`master_if` では、前のバーストの最後のビートがスライサに残っている間に次のコマンドが出ることがあります。
- それ以外で先頭がデータ無しコマンドなら、そのまま通します（ライトデータは止める）。
- 先頭がライトデータ付きで、そのバーストがまだそろっていなければ、コマンドもデータも止めます。

**レスポンス**

- SRESP は変更せず、スライサ（有効時）だけを通ります。

**レイテンシ・バッファ**

- コマンドは MCMD FIFO を通ります。ライトデータは SRAM FIFO（深さ `SRAM_PKG::WORDS`、読み出しレイテンシは `SRAM_PKG::READ_LATENCY`）を通ります。
- ライトコマンドは、ライトデータが最終ビートまで MDATA FIFO に入った時点で出せるようになります。SRAM からの読み出しを待たないため、コマンドが先頭のビートより先に出ることがあります。
- 下流でバーストのビートが受け付けられると、次のビートは `SRAM_PKG::READ_LATENCY + 2` サイクル以内に valid になります。MDATA FIFO に入ったビートが出口に出るまでに `READ_LATENCY + 2` サイクルかかる（書き込みの次のサイクルに読み出し、`READ_LATENCY` サイクル後に SRAM 出力 FIFO へ入り、その次のサイクルに先頭へ出る）ため、最後のビートが遅れて届いた短いバーストでは、最後のビートの前に隙間が入ることがあります。
- MDATA FIFO にそろったバーストの数には上限があり、上限は数を数えるカウンタ（`$clog2(MCMD_DEPTH + 1)` ビット）の最大値です。上限に達している間は、入力側でバーストの最後のビートを受け付けません（それより前のビートは受け付けます）。そろったバーストがあれば先頭のライトコマンドのバーストもそろっているため、上限に達していても止まることはありません。
- スライサは `SLAVE_SLICER`／`MASTER_SLICER` で有効にしたチャネルに 1 段入ります。

**順序**

- コマンドの順序は変わりません。データ無しコマンドがライトコマンドを追い越すことはありません。
