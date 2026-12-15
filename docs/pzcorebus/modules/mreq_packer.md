# pzcorebus_mreq_packer

メモリバスのライトデータを SRAM ベースの FIFO にバースト単位でためてから下流に出すモジュール群です。ライトコマンドは、そのライトデータが最終ビートまでそろってから出力されるため、下流ではライトデータが途切れずに流れます。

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
- `MCMD_DEPTH` は 1 以上にしてください。
- MDATA FIFO の深さは、1 バースト分のライトデータ（最大 `max_burst_length` ビート）が入る深さにしてください。それ未満ではデータがそろわず止まります。

### 動作

**入出力**

- 入出力は同じ `BUS_PKG` で、信号の値は変えません。

**送出の規則**

- ライトデータは MDATA FIFO にためます。最終ビートまでそろったバーストの数を数えます。
- 先頭のコマンドがライトデータ付きで、そのライトデータが最終ビートまでそろっていれば、コマンドと 1 バースト分のライトデータを出します。コマンドとデータは別々のサイクルで受け付けられてもかまいません。
- 上記のライト送出中（コマンド受付済みでデータ送出中を含む）は、次のコマンドを出しません。
- それ以外で先頭がデータ無しコマンドなら、そのまま通します（ライトデータは止める）。
- 先頭がライトデータ付きで、そのバーストがまだそろっていなければ、コマンドもデータも止めます。

**レスポンス**

- SRESP は変更せず、スライサ（有効時）だけを通ります。

**レイテンシ・バッファ**

- コマンドは MCMD FIFO を通ります。ライトデータは SRAM FIFO（深さ `SRAM_PKG::WORDS`、読み出しレイテンシは `SRAM_PKG::READ_LATENCY`）を通ります。
- MDATA FIFO にそろったバーストの数には上限があり、上限は MDATA FIFO の深さから決まります。上限に達している間は、入力側のライトデータを受け付けません。現在の RTL は上限を `MCMD_DEPTH` から決めており、数があふれてライトコマンドが止まることがあります（[既知の不具合 9](../known_issues.md#9-pzcorebus_mreq_packerそろったバーストの数のカウンタがあふれる)）。
- スライサは `SLAVE_SLICER`／`MASTER_SLICER` で有効にしたチャネルに 1 段入ります。

**順序**

- コマンドの順序は変わりません。データ無しコマンドがライトコマンドを追い越すことはありません。
