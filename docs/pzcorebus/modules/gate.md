# pzcorebus_gate

上流のマスタと下流のスレーブの間の接続を、`i_enable` で開閉するモジュールです。閉じている間は、上流からのアクセスを内部のダミースレーブで受けます。

| モジュール | 概要 |
|---|---|
| `pzcorebus_gate` | `i_enable = 1` のときは下流へ接続し、`i_enable = 0` のときはダミースレーブへ接続する |

## pzcorebus_gate

`i_enable = 1` の間は `slave_if` と `master_if` を接続し、`i_enable = 0` の間は `slave_if` へのアクセスをダミースレーブで受けます。`SLAVE_SLICER`／`MASTER_SLICER` で、`slave_if` 側／`master_if` 側にスライス（[slicer.md](slicer.md)）を置けます。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成を与えるパッケージ |
| `RETURN_SRESP` | param | `bbool` | `true` | `true`：閉じている間に受けたノンポステッドのコマンドにダミースレーブがレスポンスを返す。`false`：ダミースレーブはコマンドとライトデータを受け取って捨て、レスポンスを返さない |
| `SLAVE_SLICER` | param | `bbool` | `true` | `slave_if` 側にスライスを置く |
| `MASTER_SLICER` | param | `bbool` | `false` | `master_if` 側にスライスを置く |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック（スライスとダミースレーブで使用） |
| `i_rst` | input | `reset` | リセット（スライスとダミースレーブで使用） |
| `i_enable` | input | `logic` | 1：下流（`master_if`）へ接続、0：ダミースレーブへ接続 |
| `slave_if` | modport `pzcorebus_if::<PKG>::slave` | － | 上流のマスタを接続する側 |
| `master_if` | modport `pzcorebus_if::<PKG>::master` | － | 下流のスレーブを接続する側 |

### 前提条件

- `i_enable` は静的な値にしてください。動作中に切り替えると、コマンドとライトデータ、コマンドとレスポンスの対応が崩れる可能性があります。

### 動作

- `i_enable` はレジスタで受けず、そのサイクルの値で切り替えます。コマンドチャネル（MCMD）、ライトデータチャネル（MDATA）、レスポンスチャネル（SRESP）の 3 チャネルとも同じ `i_enable` で切り替えます。
  - `i_enable = 1`：MCMD と MDATA は `master_if` へ出力し、SRESP は `master_if` から受け取ります。ダミースレーブはアクセスを受けません。
  - `i_enable = 0`：MCMD と MDATA はダミースレーブが受け、`master_if.mcmd_valid` / `master_if.mdata_valid` は 0 です。SRESP はダミースレーブから受け取り、`master_if.mresp_accept` は 0 です。このため、下流のスレーブが返そうとしているレスポンスは `i_enable` が 1 に戻るまで止まります。
- 閉じている間（`i_enable = 0`）の応答は次のとおりです（`pzcorebus_dummy_slave` と同じ。詳細は [dummy.md](dummy.md) を参照）。
  - `RETURN_SRESP = true`：`TIE_OFF = false`（パラメータは既定値）と同じく、ノンポステッドのコマンドにエラーレスポンスを返します。
  - `RETURN_SRESP = false`：`TIE_OFF = true` と同じく、リクエストを受け付けるだけで、レスポンスを返しません。
- レイテンシ：`SLAVE_SLICER = true` で各チャネル 1 サイクル、`MASTER_SLICER = true` でさらに各チャネル 1 サイクル増えます。スライスを置いても毎サイクル転送できます。どちらも `false` なら `slave_if` と `master_if` の間は組み合わせ回路です。
