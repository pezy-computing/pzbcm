# pzcorebus 資料

pzcorebus は、PEZY Computing のオンチップバスです。この資料は、Veryl 版（`veryl/rtl/` 以下）を対象に、プロトコルの仕様と、interface・package・各モジュールの使い方をまとめます。

## プロトコルと interface

| 資料 | 内容 |
|---|---|
| [protocol.md](protocol.md) | プロトコルの仕様：プロファイル、チャネル、信号、コマンド、長さ、ライトデータ、レスポンス |
| [interface.md](interface.md) | `pzcorebus_pkg`、`pzcorebus_if` などの使い方 |
| [known_issues.md](known_issues.md) | RTL の既知の不具合 |

## モジュール

| 資料 | モジュール | 内容 |
|---|---|---|
| [modules/common.md](modules/common.md) | `pzcorebus_id_assigner`、`pzcorebus_if_bundler`、`pzcorebus_if_unbundler` | ID の付け替え、バスの束ね・ほどき |
| [modules/fifo.md](modules/fifo.md) | `pzcorebus_fifo` ほか | 同期 FIFO |
| [modules/async_fifo.md](modules/async_fifo.md) | `pzcorebus_async_fifo` ほか | クロックドメインをまたぐ非同期 FIFO |
| [modules/slicer.md](modules/slicer.md) | `pzcorebus_slicer` ほか | レジスタスライス |
| [modules/gate.md](modules/gate.md) | `pzcorebus_gate` | 接続の開閉 |
| [modules/selector.md](modules/selector.md) | `pzcorebus_mux`、`pzcorebus_demux` ほか | 選択信号によるマルチプレクサ・デマルチプレクサ |
| [modules/switch.md](modules/switch.md) | `pzcorebus_1_to_m_switch`、`pzcorebus_m_to_1_switch` ほか | アドレスデコードとアービトレーションを行うスイッチ |
| [modules/upsizer.md](modules/upsizer.md) | `pzcorebus_upsizer`、`pzcorebus_csrbus_upsizer` | データ幅を広げる変換 |
| [modules/downsizer.md](modules/downsizer.md) | `pzcorebus_downsizer` | データ幅を狭める変換 |
| [modules/mreq_aligner.md](modules/mreq_aligner.md) | `pzcorebus_mreq_aligner` ほか | ライトデータがコマンドより先に出ないようにする |
| [modules/mreq_packer.md](modules/mreq_packer.md) | `pzcorebus_mreq_packer` | ライトデータをバースト単位でためてから出す |
| [modules/csrbus_adapter.md](modules/csrbus_adapter.md) | `pzcorebus_csrbus_adapter` | メモリバスから CSR バスへの変換 |
| [modules/axi_bridge.md](modules/axi_bridge.md) | `pzcorebus_axi2corebus_simple_bridge`、`pzcorebus_corebus2axi_simple_bridge` | AXI4 との変換 |
| [modules/dummy.md](modules/dummy.md) | `pzcorebus_dummy_master`、`pzcorebus_dummy_slave` ほか | 未接続のバスの終端 |
| [modules/debug.md](modules/debug.md) | `pzcorebus_debug_*` | デバッグ用のカウンタ |
