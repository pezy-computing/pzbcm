# pzcorebus_dummy

未使用のポートを処理するためのダミーのマスタ・スレーブです。ダミーマスタはリクエストを出さない固定値を出力し、ダミースレーブはリクエストを受け付けて、レスポンスを返さないか、固定のエラーレスポンスを返します。

| モジュール | 概要 |
|---|---|
| `pzcorebus_dummy_master` | リクエストを出さないマスタ。全出力を 0 に固定する |
| `pzcorebus_dummy_slave` | リクエストを受け付けるスレーブ。`TIE_OFF = true` では応答しない。`false` では non-posted リクエストに固定のレスポンスを返す |
| `pzcorebus_sresp_dummy_slave` | レスポンスチャネル（SRESP）の出力だけを 0 に固定する |
| `pzcorebus_array_dummy_master` | `pzcorebus_dummy_master` の配列版 |
| `pzcorebus_array_dummy_slave` | `pzcorebus_dummy_slave` の配列版 |
| `pzcorebus_array_dummy` | `pzcorebus_array_dummy_slave` と `pzcorebus_array_dummy_master` をまとめたもの |
| `pzcorebus_bundled_dummy_master` | `pzcorebus_bundled_if` 用のダミーマスタ |
| `pzcorebus_bundled_dummy_slave` | `pzcorebus_bundled_if` 用のダミースレーブ（応答しない） |

## pzcorebus_dummy_master

接続先のスレーブにリクエストを出さないマスタです。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成 |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `master_if` | modport `pzcorebus_if::<PKG>::master` | － | 未使用のスレーブ側ポートに接続する |

### 動作

- `mcmd_valid`、`mdata_valid` を 0、MCMD と MDATA のペイロード（`mcmd`、`mid`、`maddr`、`mlength`、`mparam`、`minfo`、`mdata`、`mdata_byteen`、`mdata_last`）をすべて 0 に固定します。
- `mresp_accept` も 0 です。
- クロック・リセットはなく、組み合わせ回路だけです。

## pzcorebus_dummy_slave

接続元のマスタからのリクエストを受け付けるスレーブです。`TIE_OFF` で、受け付けるだけ（応答しない）か、エラーレスポンスを返すかを選びます。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成 |
| `TIE_OFF` | param | `bbool` | `false` | `true`：受け付けるだけで応答しない。`false`：non-posted リクエストにレスポンスを返す |
| `SERROR` | param | `bbool` | `true` | レスポンスの `serror` の値（BROADCAST を除く） |
| `CUSTOM_SDATA` | param | `bbool` | `false` | `true` でレスポンスデータに `SDATA` を使う |
| `SDATA` | param | `PKG::pzcorebus_sdata` | `'0` | `CUSTOM_SDATA = true` のときのレスポンスデータ |
| `REPORT_WARNING` | param | `bbool` | `true` | BROADCAST 以外のリクエストが来たときに警告を出すかどうか。Veryl が RTL 中で警告を出す機能に対応するまでは未実装で、値は使われない |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `slave_if` | modport `pzcorebus_if::<PKG>::slave` | － | 未使用のマスタ側ポートに接続する |

### 前提条件

- `TIE_OFF = true` は、posted リクエストしか来ないポートに使ってください。non-posted リクエストを受けると、マスタはレスポンスを待ち続けます。

### 動作

#### `TIE_OFF = true`

- `scmd_accept = 1`、`sdata_accept = 1` で、すべてのリクエストを即座に受け付けます。
- `sresp_valid = 0` で、レスポンスは返しません。SRESP のペイロードはすべて 0 です。

#### `TIE_OFF = false`

リクエストを 1 つずつ処理します。

- レスポンスの内容（non-posted リクエストを受け付けたときに決める）：
  - `serror`：BROADCAST なら 0、それ以外は `SERROR`。
  - `sdata`：`CUSTOM_SDATA = true` なら `SDATA`。それ以外はメモリプロファイルで `32'hdead_beaf`、CSR プロファイルで `32'hdead_dead` をデータ幅分繰り返した値。
  - `sinfo`：0。
- CSR プロファイル：
  - レスポンス送信中は `scmd_accept = 0` です。
  - posted リクエストは受け付けるだけです。
- メモリプロファイル（MEMORY_L / MEMORY_H）：
  - MCMD を受け付けると `scmd_accept = 0` になります（posted の MESSAGE を除く）。データ付きコマンドなら、MDATA を最後のビートまで受け付けます。
  - 最後の MDATA を受け付けた時点で、posted なら `scmd_accept = 1` に戻します。non-posted ならレスポンスの最終ビートが受け付けられるまで `scmd_accept = 0` のままです。
  - MEMORY_H では、`response_boundary` での分割は行いません。
- レスポンスを返すタイミング：
  - READ には、MCMD を受け付けた後すぐに返します。
  - MESSAGE_NP には、すぐに返します。現在の RTL はレスポンスを返さずに止まります（[既知の不具合 7](../known_issues.md#7-pzcorebus_dummy_slavemessage_np-を受けると止まる)）。
  - ライトデータを伴う non-posted のコマンド（WRITE_NP、ATOMIC_NP）には、ライトデータの最後のビートを受け取ってから返します。現在の RTL は ATOMIC_NP にライトデータを受け取る前に応答することがあります（[既知の不具合 8](../known_issues.md#8-pzcorebus_dummy_slaveatomic_np-にライトデータを受け取る前に応答する)）。

## pzcorebus_sresp_dummy_slave

レスポンスチャネル（SRESP）の出力を 0 に固定します。ジェネリックインターフェースで `slave_sresp` modport を持つインターフェース（`pzcorebus_if`、`pzcorebus_sresp_if` など）を受けます。

### ジェネリクス・パラメータ

なし。

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `slave_if` | `interface::slave_sresp`（ジェネリックインターフェース） | － | SRESP のスレーブ側 |

### 前提条件

- リクエストを受け付ける信号（`scmd_accept`、`sdata_accept`）は、別に駆動してください。

### 動作

- `sresp_valid = 0`、`sresp`、`sid`、`serror`、`sdata`、`sinfo`、`sresp_uniten`、`sresp_last` をすべて 0 に固定します。

## pzcorebus_array_dummy_master

`MASTERS` 個の `pzcorebus_dummy_master` を並べたものです。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成 |
| `MASTERS` | param | `u32` | `2` | 配列の要素数 |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `master_if` | modport `pzcorebus_if::<PKG>::master [MASTERS]` | － | 各要素に `pzcorebus_dummy_master` を接続する |

### 動作

- 各要素の動作は `pzcorebus_dummy_master` と同じです。

## pzcorebus_array_dummy_slave

`SLAVES` 個の `pzcorebus_dummy_slave` を並べたものです。パラメータは全要素で共通です。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成 |
| `SLAVES` | param | `u32` | `2` | 配列の要素数 |
| `TIE_OFF` | param | `bbool` | `false` | `pzcorebus_dummy_slave` と同じ |
| `SERROR` | param | `bbool` | `true` | 同上 |
| `CUSTOM_SDATA` | param | `bbool` | `false` | 同上 |
| `SDATA` | param | `PKG::pzcorebus_sdata` | `'0` | 同上 |
| `REPORT_WARNING` | param | `bbool` | `true` | 同上（未使用） |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `slave_if` | modport `pzcorebus_if::<PKG>::slave [SLAVES]` | － | 各要素に `pzcorebus_dummy_slave` を接続する |

### 動作

- 各要素の動作は `pzcorebus_dummy_slave` と同じです。

## pzcorebus_array_dummy

`pzcorebus_array_dummy_slave`（`SLAVES` 個）と `pzcorebus_array_dummy_master`（`MASTERS` 個）を 1 つにまとめたものです。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成 |
| `SLAVES` | param | `u32` | `2` | ダミースレーブの数 |
| `MASTERS` | param | `u32` | `SLAVES` | ダミーマスタの数 |
| `TIE_OFF` | param | `bbool` | `false` | ダミースレーブに渡す |
| `SERROR` | param | `bbool` | `true` | 同上 |
| `CUSTOM_SDATA` | param | `bbool` | `false` | 同上 |
| `SDATA` | param | `PKG::pzcorebus_sdata` | `'0` | 同上 |
| `REPORT_WARNING` | param | `bbool` | `true` | 同上（未使用） |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `slave_if` | modport `pzcorebus_if::<PKG>::slave [SLAVES]` | － | ダミースレーブ側 |
| `master_if` | modport `pzcorebus_if::<PKG>::master [MASTERS]` | － | ダミーマスタ側 |

### 動作

- `slave_if` は `pzcorebus_array_dummy_slave`、`master_if` は `pzcorebus_array_dummy_master` と同じ動作です。両者の間に接続はありません。

## pzcorebus_bundled_dummy_master

`pzcorebus_bundled_if` 用のダミーマスタです。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成 |
| `N_MREQ` | ジェネリクス | `u32` | なし | リクエスト（MCMD・MDATA）の本数 |
| `N_SRESP` | ジェネリクス | `u32` | なし | レスポンス（SRESP）の本数 |
| `MRESP_ACCEPT` | param | `lbool` | `true` | 各 `mresp_accept` に出力する値 |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `master_if` | modport `pzcorebus_bundled_if::<PKG, N_MREQ, N_SRESP>::master` | － | 未使用のスレーブ側ポートに接続する |

### 動作

- `N_MREQ` 本すべての `mcmd_valid`、`mdata_valid` を 0、MCMD・MDATA のペイロードを 0 に固定します。
- `N_SRESP` 本すべての `mresp_accept` を `MRESP_ACCEPT` に固定します（`pzcorebus_dummy_master` と異なり既定は 1）。

## pzcorebus_bundled_dummy_slave

`pzcorebus_bundled_if` 用のダミースレーブです。レスポンスは返しません。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成 |
| `N_MREQ` | ジェネリクス | `u32` | なし | リクエスト（MCMD・MDATA）の本数 |
| `N_SRESP` | ジェネリクス | `u32` | なし | レスポンス（SRESP）の本数 |
| `SCMD_ACCEPT` | param | `lbool` | `true` | 各 `scmd_accept` に出力する値 |
| `SDATA_ACCEPT` | param | `lbool` | `true` | 各 `sdata_accept` に出力する値 |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `slave_if` | modport `pzcorebus_bundled_if::<PKG, N_MREQ, N_SRESP>::slave` | － | 未使用のマスタ側ポートに接続する |

### 動作

- `N_MREQ` 本すべての `scmd_accept` を `SCMD_ACCEPT`、`sdata_accept` を `SDATA_ACCEPT` に固定します。
- `N_SRESP` 本すべての `sresp_valid` を 0、SRESP のペイロードを 0 に固定します。non-posted リクエストにも応答しません（`pzcorebus_dummy_slave` の `TIE_OFF = true` 相当）。
