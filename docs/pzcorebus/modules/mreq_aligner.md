# pzcorebus_mreq_aligner

メモリバスで、ライトデータ（MDATA）が対応するコマンド（MCMD）より先に出ないようにするモジュール群です。次のコマンドも、前のライトデータが終わるまで出しません。

| モジュール | 概要 |
|---|---|
| `pzcorebus_mreq_aligner` | `pzcorebus_if` 全体（MCMD/MDATA/SRESP）を受ける版。SRESP は変更せずに通す（または FIFO） |

## pzcorebus_mreq_aligner

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスパッケージ（両側共通） |
| `WAIT_FOR_DATA` | param | `bbool` | `false` | `true` のとき、ライトデータ付きコマンドは最初のライトデータが valid になるまで出さない |
| `THROUGH_NO_DATA_COMMAND` | param | `bbool` | `false` | `true` のとき、前のライトデータ待ちの間もデータ無しコマンドを通す |
| `SLAVE_FIFO` | param | `bbool` | `false` | スレーブ側に FIFO（MCMD/MDATA/SRESP）を入れる |
| `SLAVE_FIFO_MCMD_DEPTH` | param | `u32` | `2` | MCMD FIFO の段数 |
| `SLAVE_FIFO_MDATA_DEPTH` | param | `u32` | `2` | MDATA FIFO の段数 |
| `SLAVE_FIFO_SRESP_DEPTH` | param | `u32` | `2` | SRESP FIFO の段数 |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `o_mcmd` | output（未接続可） | `PKG::pzcorebus_bundled_mcmd` | 現在処理中のライトデータに対応するコマンド（下記） |
| `o_mcmd_done` | output（未接続可） | `logic` | コマンドを受け付け済みで、ライトデータの完了を待っている状態 |
| `o_mdata_done` | output（未接続可） | `logic` | ライトデータを最後まで受け付け済みで、コマンドの受付を待っている状態 |
| `slave_if` | `pzcorebus_if::<PKG>::slave` | - | 上流のマスターを接続する |
| `master_if` | `pzcorebus_if::<PKG>::master` | - | 下流のスレーブを接続する |

### 前提条件

- メモリプロファイル（MEMORY_L／MEMORY_H）で使ってください。CSR には対応しません。

### 動作

- 入出力は同じ `PKG` で、信号の値は変えません（valid/accept だけを制御）。

**整列の規則**

- ライトデータ：
  - コマンドがまだ受け付けられていないときは、先頭のコマンドがライトデータ付きで valid の間だけライトデータを通します。
  - コマンドが先に受け付けられた場合は、最終ビート（`mdata_last`）まで通します。
  - データが先に最終ビートまで受け付けられた場合は、コマンドが受け付けられるまで次のデータを止めます。
- コマンド：
  - ライトデータ付きコマンドを受け付け、まだデータが最終ビートに達していなければ、データ完了まで次のコマンドを止めます。`THROUGH_NO_DATA_COMMAND = true` なら、この間もデータ無しコマンド（リード、メッセージなど）は通します。
  - `WAIT_FOR_DATA = true` のとき、ライトデータ付きコマンドは、最初のライトデータが valid になるまで出しません。

**o_mcmd**

- コマンドが受け付けられる前は、入力側の現在のコマンドを出します。ライトデータ付きコマンドを受け付けた後は、そのライトデータが終わるまで、受け付けたコマンドを出します。下流でライトデータに対応するコマンド情報を参照するのに使えます。

**SRESP**

- レスポンスは変更しません。

**レイテンシ・バッファ**

- 整列部にサイクルの遅れはありません。`SLAVE_FIFO = true` のときのみ FIFO が入ります。
