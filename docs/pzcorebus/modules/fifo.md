# pzcorebus_fifo

pzcorebus の各チャネルに同期 FIFO を挿入するモジュール群です。マスタとスレーブの間でコマンド・ライトデータ・レスポンスをバッファリングします。

| モジュール | 概要 |
|---|---|
| `pzcorebus_fifo` | コマンドチャネル（MCMD）、ライトデータチャネル（MDATA）、レスポンスチャネル（SRESP）の 3 チャネルすべてに FIFO を挿入する |
| `pzcorebus_mreq_fifo` | リクエスト側（MCMD と MDATA）だけに FIFO を挿入する |
| `pzcorebus_mcmd_fifo` | コマンドチャネル（MCMD）だけに FIFO を挿入する |
| `pzcorebus_sresp_fifo` | レスポンスチャネル（SRESP）だけに FIFO を挿入する |

## 共通の動作

チャネルごとに独立した FIFO を挿入します。各 FIFO の動作は次のとおりです。

- 入力側の accept（`scmd_accept` / `sdata_accept` / `mresp_accept`）は FIFO が full でないときに 1、出力側の valid（`mcmd_valid` / `mdata_valid` / `sresp_valid`）は FIFO が空でないときに 1 になります。入力側の accept は出力側の accept に依存しないため、FIFO を挟むと accept の組み合わせ回路パスが切れます。
- 入力でハンドシェイクが成立したビートは、最短で次のサイクルに出力側で valid になります（レイテンシ 1 サイクル）。これは `FLAG_FF_OUT`、`DATA_FF_OUT` の値によらず同じです。
- full は格納数が `DEPTH` 以上のときに 1 になります。full のサイクルは、同じサイクルに出力側で取り出しがあっても入力を受け付けません。したがって段数 1 では 1 ビート／2 サイクルが上限で、毎サイクル転送するには段数 2 以上が必要です。
- almost_full は格納数が `THRESHOLD` 以上のときに 1 になります。
- `FLAG_FF_OUT = true` のときは empty / almost_full / full をフリップフロップから直接出力します。`false` のときは組み合わせ回路を経由して出力します。
- `DATA_FF_OUT = true` のときは出力データをフリップフロップから出力します。`false` のときは記憶素子の読み出し値をそのまま出力します。
- `RESET_DATA_FF = true` のときは、`DATA_FF_OUT` による出力データ用フリップフロップをリセットします。
- `i_clear` が 1 のサイクルに FIFO を空にします。格納されていたデータの値自体はクリアしません。
- FIFO は先入れ先出しなので、各チャネル内のビートの順序は保たれます。チャネルごとに独立した FIFO なので、チャネル間（MCMD と MDATA、リクエストとレスポンス）の相対的なタイミングは保たれません。プロトコル上のチャネル間の関係（`../protocol.md` を参照）は FIFO の前後で変わりません。
- `<CH>_VALID = false` または `<CH>_DEPTH = 0` のチャネルは FIFO を置かず、入力と出力を直結します（レイテンシ 0）。このときそのチャネルの状態出力は `o_empty = 1`、`o_almost_full = 0`、`o_full = 0` に固定されます。

## ジェネリクス・パラメータ

4 モジュールで共通です。各モジュールは、自分が扱うチャネルのパラメータだけを持ちます。

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 | 持つモジュール |
|---|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成を与えるパッケージ | すべて |
| `MCMD_DEPTH` | param | `u32` | `2` | MCMD FIFO の段数。0 で素通し | `fifo`、`mreq_fifo`、`mcmd_fifo` |
| `MCMD_THRESHOLD` | param | `u32` | `MCMD_DEPTH` | MCMD FIFO の almost_full のしきい値 | `fifo`、`mreq_fifo`、`mcmd_fifo` |
| `MCMD_VALID` | param | `bbool` | `true` | `false` で MCMD FIFO を置かない（素通し） | `fifo`、`mreq_fifo`、`mcmd_fifo` |
| `MDATA_DEPTH` | param | `u32` | `2` | MDATA FIFO の段数。0 で素通し | `fifo`、`mreq_fifo` |
| `MDATA_THRESHOLD` | param | `u32` | `MDATA_DEPTH` | MDATA FIFO の almost_full のしきい値 | `fifo`、`mreq_fifo` |
| `MDATA_VALID` | param | `bbool` | `true` | `false` で MDATA FIFO を置かない（素通し） | `fifo`、`mreq_fifo` |
| `SRESP_DEPTH` | param | `u32` | `2` | SRESP FIFO の段数。0 で素通し | `fifo`、`sresp_fifo` |
| `SRESP_THRESHOLD` | param | `u32` | `SRESP_DEPTH` | SRESP FIFO の almost_full のしきい値 | `fifo`、`sresp_fifo` |
| `SRESP_VALID` | param | `bbool` | `true` | `false` で SRESP FIFO を置かない（素通し） | `fifo`、`sresp_fifo` |
| `FLAG_FF_OUT` | param | `bbool` | `true` | 状態フラグをフリップフロップから直接出力する（全チャネル共通） | すべて |
| `DATA_FF_OUT` | param | `bbool` | `true` | 出力データをフリップフロップ出力にする（全チャネル共通） | すべて |
| `RESET_DATA_FF` | param | `bbool` | `true` | 出力データ用フリップフロップをリセットする（全チャネル共通） | すべて |

## ポート

4 モジュールで共通です。状態出力の幅と、`slave_if`・`master_if` の modport がモジュールごとに異なります。

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `i_clear` | input | `logic` | FIFO のクリア。全チャネル共通。既定値 `false`（未接続可） |
| `o_empty` | output | 下表 | 各 FIFO の empty。未接続可 |
| `o_almost_full` | output | 下表 | 各 FIFO の almost_full。未接続可 |
| `o_full` | output | 下表 | 各 FIFO の full。未接続可 |
| `slave_if` | modport | － | 上流のマスタを接続する側 |
| `master_if` | modport | － | 下流のスレーブを接続する側 |

| モジュール | 状態出力の型（ビットの割り当て） | `slave_if` | `master_if` |
|---|---|---|---|
| `pzcorebus_fifo` | `logic<3>`（`[0]` MCMD、`[1]` MDATA、`[2]` SRESP） | `pzcorebus_if::<PKG>::slave` | `pzcorebus_if::<PKG>::master` |
| `pzcorebus_mreq_fifo` | `logic<2>`（`[0]` MCMD、`[1]` MDATA） | `pzcorebus_mreq_if::<PKG>::slave_mreq` | `pzcorebus_mreq_if::<PKG>::master_mreq` |
| `pzcorebus_mcmd_fifo` | `logic` | `pzcorebus_if::<PKG>::slave_mcmd` | `pzcorebus_if::<PKG>::master_mcmd` |
| `pzcorebus_sresp_fifo` | `logic` | `pzcorebus_sresp_if::<PKG>::slave_sresp` | `pzcorebus_sresp_if::<PKG>::master_sresp` |

## 動作

- `i_clear` は、モジュール内のすべての FIFO に同時に効きます。
