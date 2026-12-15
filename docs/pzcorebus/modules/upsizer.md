# pzcorebus_upsizer

データ幅の狭いバス（スレーブ側）を、データ幅の広いバス（マスター側）に変換するモジュール群です。メモリバス用の `pzcorebus_upsizer` と、CSR バス専用の `pzcorebus_csrbus_upsizer` があります。

| モジュール | 概要 |
|---|---|
| `pzcorebus_upsizer` | メモリバス（MEMORY_H）のデータ幅を拡大する。ライトデータを広いビートにまとめ、レスポンスを狭いビートに分解する |
| `pzcorebus_csrbus_upsizer` | CSR バスのデータ幅を拡大する。ノンポステッド要求は 1 つずつ処理する |

## pzcorebus_upsizer

スレーブ側バス `SLAVE_PKG` を受け、データ幅が `MASTER_PKG::BUS_CONFIG.data_width / SLAVE_PKG::BUS_CONFIG.data_width` 倍のマスター側バス `MASTER_PKG` に出力します。
コマンドはそのまま転送し、ライトデータチャネル（MDATA）の複数ビートを 1 ビートにまとめ、レスポンスチャネル（SRESP）の 1 ビートを複数ビートに分解して返します。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `SLAVE_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | スレーブ側（狭い側）のバスパッケージ |
| `MASTER_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | マスター側（広い側）のバスパッケージ |
| `SLAVE_FIFO` | param | `bbool` | `false` | スレーブ側 FIFO を有効にする |
| `SLAVE_FIFO_MCMD_DEPTH` | param | `u32` | `2` | スレーブ側 MCMD FIFO の段数 |
| `SLAVE_FIFO_MDATA_DEPTH` | param | `u32` | `2` | スレーブ側 MDATA FIFO の段数 |
| `SLAVE_FIFO_SRESP_DEPTH` | param | `u32` | `2` | スレーブ側 SRESP FIFO の段数 |
| `MASTER_FIFO` | param | `bbool` | `false` | マスター側 FIFO（全チャネル）を有効にする |
| `MASTER_FIFO_MCMD_DEPTH` | param | `u32` | `2` | マスター側 MCMD FIFO の段数 |
| `MASTER_FIFO_MDATA_DEPTH` | param | `u32` | `2` | マスター側 MDATA FIFO の段数 |
| `MASTER_FIFO_SRESP_DEPTH` | param | `u32` | `2` | マスター側 SRESP FIFO の段数 |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `slave_if` | `pzcorebus_if::<SLAVE_PKG>::slave` | - | 狭い側。上流のマスターを接続する |
| `master_if` | `pzcorebus_if::<MASTER_PKG>::master` | - | 広い側。下流のスレーブを接続する |

### 前提条件

- 両側とも MEMORY_H プロファイルにしてください（[protocol.md](../protocol.md#9-幅の変換)）。CSR のデータ幅の変換には、`pzcorebus_csrbus_upsizer` を使ってください。
- `data_width` 以外のパラメータは、両側で一致させてください。

### 動作

**プロファイル**

- 現在の RTL は CSR の `SLAVE_PKG` を指定してもエラーにならず、正しく変換しない回路ができます（[既知の不具合 10](../known_issues.md#10-pzcorebus_upsizer使われない-csr-用の分岐が残っている)）。

**コマンド（MCMD）**

- 全フィールドをそのまま転送します。

**ライトデータ（MDATA）**

- スレーブ側の各ビートを、マスター側ワード内のレーン（スレーブ側のデータ幅ごとの区間）に並べて、1 ビートにまとめます。
  - 最初のビートのレーンは、`maddr` が示すマスター側ワード内の位置です。アトミックとメッセージではレーン 0 から始めます。
  - 以降はビートごとに次のレーンに進みます。
- 最上位レーンのビート、またはスレーブ側の `mdata_last` のビートを受けたときに、マスター側に 1 ビート出力します。
- そのビートで書かれなかったレーンの `mdata_byteen` は 0 です。そのレーンの `mdata` は不定です。

**レスポンス（SRESP）**

- マスター側の 1 ビートを、スレーブ側のデータ幅ごとの複数ビートに分けて返します。
  - サブレスポンス（`sresp_last[1]` で区切られる単位）の先頭ビートでは、`sresp_uniten` が立っている最初の区間から返します。以降はスレーブ側のビートごとに次の区間に進みます。
  - マスター側ビートの `sresp_uniten` が立っている最後の区間を返したときに、そのマスター側ビートを受け取ります。
- スレーブ側の `sresp_uniten` は、マスター側 `sresp_uniten` のうち出力区間の部分だけを残したものです。
- データ無しレスポンス（`RESPONSE`）は 1:1 で転送します。
- `sresp`・`sid`・`serror`・`sinfo` はマスター側の値をそのまま出力します。

**レイテンシ・バッファ**

- 変換部ではサイクルの遅れはありません。ライトデータは、マスター側の 1 ビートがそろうまで保持してから出力します。

## pzcorebus_csrbus_upsizer

CSR バス用のアップサイザです。スレーブ側のデータを全レーンに複製し、アドレスで決まるレーンだけバイトイネーブルを立てて出力します。リードデータはそのレーンから取り出して返します。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `SLAVE_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | スレーブ側（狭い側）の CSR バスパッケージ |
| `MASTER_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | マスター側（広い側）の CSR バスパッケージ。`use_byte_enable = true` であること |
| `SLAVE_MCMD_SLICER` | param | `bbool` | `false` | スレーブ側スライサの MCMD 段を有効にする |
| `SLAVE_SRESP_SLICER` | param | `bbool` | `false` | スレーブ側スライサの SRESP 段を有効にする |
| `MASTER_MCMD_SLICER` | param | `bbool` | `false` | マスター側スライサの MCMD 段を有効にする |
| `MASTER_SRESP_SLICER` | param | `bbool` | `false` | マスター側スライサの SRESP 段を有効にする |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `slave_if` | `pzcorebus_if::<SLAVE_PKG>::slave` | - | 狭い側 |
| `master_if` | `pzcorebus_if::<MASTER_PKG>::master` | - | 広い側 |

### 前提条件

- 両側とも CSR プロファイルにしてください。
- マスター側（広い側）は `use_byte_enable = true` にしてください。バイトイネーブルがないと、同じ広いワードの別のレーンにも書き込んでしまいます。

### 動作

**コマンド**

- `mcmd`・`mid`・`maddr`・`minfo` はそのまま出力します。
- 対象レーンの `mdata_byteen` には、スレーブ側が `use_byte_enable` のときはスレーブ側の `mdata_byteen`、そうでなければ全ビット 1 を入れます。他のレーンは 0 です。

**レスポンス**

- `sresp`・`sid`・`serror`・`sinfo` はそのまま返します。

**順序・同時処理数**

- ノンポステッドコマンドを受け付けると、そのレスポンスを返し終えるまで次のコマンドを受け付けません。

**レイテンシ・バッファ**

- 変換部ではサイクルの遅れはありません。両側の `pzcorebus_slicer`（[slicer.md](slicer.md)）をパラメータで有効にすると、それぞれ 1 段のレジスタが入ります。
