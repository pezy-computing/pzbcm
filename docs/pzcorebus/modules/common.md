# pzcorebus_common

pzcorebus のインターフェースまわりの小さな共通モジュールです。ID の付け替えと、複数本のバスを 1 つのインターフェースに束ねる／分ける変換を行います。いずれもフリップフロップを持たない組み合わせ回路です。

| モジュール | 概要 |
|---|---|
| `pzcorebus_id_assigner` | コマンドの `mid` にベース ID を付加し、レスポンスの `sid` からローカル ID を取り出す |
| `pzcorebus_if_bundler` | `pzcorebus_mreq_if` の配列と `pzcorebus_sresp_if` の配列を `pzcorebus_bundled_if`（[interface.md](../interface.md#7-複数のバスを束ねる)）にまとめる |
| `pzcorebus_if_unbundler` | `pzcorebus_bundled_if` を `pzcorebus_mreq_if` の配列と `pzcorebus_sresp_if` の配列に分ける |

## pzcorebus_id_assigner

マスタ側から来たコマンドの ID（`mid`）の下位をローカル ID として残し、そこに `i_base_id` を付加して下流へ出力します。レスポンスの ID（`sid`）からはローカル ID の部分だけを取り出して上流へ返します。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成を与えるパッケージ |
| `LOCAL_ID_WIDTH` | param | `u32` | `PKG::BUS_CONFIG.id_width - 1` | ローカル ID のビット幅。`id_width - 1` 以下 |
| `LOCAL_ID_LSB` | param | `u32` | `0` | 出力側の ID でローカル ID を置く LSB 位置 |
| `BASE_ID_WIDTH` | param | `u32` | `PKG::BUS_CONFIG.id_width - LOCAL_ID_WIDTH` | ベース ID のビット幅。1 以上 |
| `BASE_ID_LSB` | param | `u32` | `LOCAL_ID_WIDTH` | 出力側の ID でベース ID を置く LSB 位置 |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_base_id` | input | `logic<BASE_ID_WIDTH>` | 付加するベース ID |
| `slave_if` | modport `pzcorebus_if::<PKG>::slave` | － | 上流のマスタを接続する側 |
| `master_if` | modport `pzcorebus_if::<PKG>::master` | － | 下流のスレーブを接続する側 |

### 前提条件

- ローカル ID とベース ID の範囲は、重ならないようにしてください。
- `BASE_ID_WIDTH` は 1 以上にしてください（`LOCAL_ID_WIDTH <= id_width - 1`）。

### 動作

- `mid` と `sid` 以外の信号（valid / accept を含む）は `slave_if` と `master_if` の間で直結します。
- コマンド：`master_if.mid` を次のように作ります。
  - `BASE_ID_LSB` から `BASE_ID_WIDTH` ビットの範囲に、`i_base_id` を割り付けます。
  - `LOCAL_ID_LSB` から `LOCAL_ID_WIDTH` ビットの範囲に、`slave_if.mid` の下位 `LOCAL_ID_WIDTH` ビットを割り付けます。
  - それ以外のビットは 0 です。
- レスポンス：`master_if.sid` の `LOCAL_ID_LSB` から `LOCAL_ID_WIDTH` ビットの範囲を、`slave_if.sid` の下位に割り付けます。それ以外のビットは 0 です。
- レスポンスでは、ベース ID の部分を取り除くだけで、`i_base_id` と一致するかどうかは確認しません。

## pzcorebus_if_bundler

`N_MREQ` 本のリクエストインターフェースと `N_SRESP` 本のレスポンスインターフェースを、1 つの `pzcorebus_bundled_if` にまとめます。まとめた側（`bundled_if`）がマスタになります。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成を与えるパッケージ |
| `N_MREQ` | ジェネリクス | `u32` | なし | リクエストインターフェースの本数 |
| `N_SRESP` | ジェネリクス | `u32` | なし | レスポンスインターフェースの本数 |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `mreq_if` | `interface::slave_mreq [N_MREQ]` | － | 上流のリクエスト。modport `slave_mreq` を持つインターフェース（`pzcorebus_mreq_if::<PKG>` など）の配列 |
| `sresp_if` | `interface::slave_sresp [N_SRESP]` | － | 上流へ返すレスポンス。modport `slave_sresp` を持つインターフェース（`pzcorebus_sresp_if::<PKG>` など）の配列 |
| `bundled_if` | modport `pzcorebus_bundled_if::<PKG, N_MREQ, N_SRESP>::master` | － | まとめたバス |

### 動作

- `mreq_if[i]` の MCMD と MDATA の各信号を `bundled_if` の `[i]` 要素へ、`bundled_if` の SRESP の `[i]` 要素を `sresp_if[i]` へ、信号ごとに直結します。accept は逆向きに直結します。
- MDATA の信号はプロファイルによらず接続します。
- `N_MREQ` と `N_SRESP` は異なる値でもかまいません。リクエストとレスポンスの要素の対応づけはこのモジュールでは行いません。

## pzcorebus_if_unbundler

`pzcorebus_bundled_if` を、`N_MREQ` 本のリクエストインターフェースと `N_SRESP` 本のレスポンスインターフェースに分けます。`pzcorebus_if_bundler` の逆の変換です。束ねた側（`bundled_if`）がスレーブになります。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成を与えるパッケージ |
| `N_MREQ` | ジェネリクス | `u32` | なし | リクエストインターフェースの本数 |
| `N_SRESP` | ジェネリクス | `u32` | なし | レスポンスインターフェースの本数 |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `bundled_if` | modport `pzcorebus_bundled_if::<PKG, N_MREQ, N_SRESP>::slave` | － | 束ねたバス |
| `mreq_if` | `interface::master_mreq [N_MREQ]` | － | 下流へのリクエスト。modport `master_mreq` を持つインターフェース（`pzcorebus_mreq_if::<PKG>` など）の配列 |
| `sresp_if` | `interface::master_sresp [N_SRESP]` | － | 下流からのレスポンス。modport `master_sresp` を持つインターフェース（`pzcorebus_sresp_if::<PKG>` など）の配列 |

### 動作

- `bundled_if` の MCMD と MDATA の `[i]` 要素を `mreq_if[i]` へ、`sresp_if[i]` の SRESP の各信号を `bundled_if` の `[i]` 要素へ、信号ごとに直結します。accept は逆向きに直結します。
- MDATA の信号はプロファイルによらず接続します。
