# pzcorebus の interface と package の使い方

Veryl 版の pzcorebus（`veryl/rtl/pzcorebus_common`）で、バスを定義して接続する方法をまとめます。
信号の意味と規則は [protocol.md](protocol.md) を参照してください。

## 目次

1. [構成](#1-構成)
2. [バスの package を作る](#2-バスの-package-を作る)
3. [interface を作る](#3-interface-を作る)
4. [modport](#4-modport)
5. [interface の関数](#5-interface-の関数)
6. [まとめた形と詰めた形](#6-まとめた形と詰めた形)
7. [複数のバスを束ねる](#7-複数のバスを束ねる)

## 1. 構成

| 名前 | 種類 | 内容 |
|---|---|---|
| `pzcorebus_pkg::<...>` | ジェネリック package | パラメータから、バスの設定（`BUS_CONFIG`）と信号の型を作る |
| `pzcorebus_mreq_if::<PKG>` | interface | コマンドチャネルとライトデータチャネル |
| `pzcorebus_sresp_if::<PKG>` | interface | レスポンスチャネル |
| `pzcorebus_if::<PKG>` | interface | 上の 2 つを合わせた、バス全体 |
| `pzcorebus_bundled_if::<PKG, N_MREQ, N_SRESP>` | interface | 複数のバスの信号を配列で束ねたもの |

モジュールは、バスの package を `PKG: pzcorebus_proto_pkg` のジェネリクスで受け取ります。interface も同じ package で作ります。

## 2. バスの package を作る

`pzcorebus_pkg` にパラメータを渡し、`alias package` で名前を付けます。パラメータの意味は [protocol.md の 10. パラメータ](protocol.md#10-パラメータ) を参照してください。

```veryl
alias package MEM_BUS_PKG = pzcorebus_pkg::<
  pzcorebus_common_pkg::PZCOREBUS_MEMORY_H, // profile
  8   , // id_width
  32  , // address_width
  128 , // data_width
  true, // use_byte_enable
  32  , // max_length
  8   , // atomic_command_width
  4   , // message_code_width
  0   , // request_info_width
  0   , // response_info_width
  32  , // unit_data_width
  256 , // max_data_width
  64  , // response_boundary
>;
```

- パラメータは位置で渡します。順と型は次のとおりです。

  | 順 | パラメータ | 型 |
  |---|---|---|
  | 1 | `profile` | `pzcorebus_profile`（`PZCOREBUS_CSR`、`PZCOREBUS_MEMORY_L`、`PZCOREBUS_MEMORY_H`） |
  | 2 | `id_width` | `u16` |
  | 3 | `address_width` | `u16` |
  | 4 | `data_width` | `u16` |
  | 5 | `use_byte_enable` | `bbool` |
  | 6 | `max_length` | `u16` |
  | 7 | `atomic_command_width` | `u16` |
  | 8 | `message_code_width` | `u16` |
  | 9 | `request_info_width` | `u16` |
  | 10 | `response_info_width` | `u16` |
  | 11 | `unit_data_width` | `u16` |
  | 12 | `max_data_width` | `u16` |
  | 13 | `response_boundary` | `u16` |

- プロファイルで使わないパラメータの値は使われません。任意の値でかまいません。
- 別のバスのパラメータは、`OTHER_PKG::BUS_CONFIG.data_width` のように参照できます。

### package が持つもの

| 名前 | 内容 |
|---|---|
| `BUS_CONFIG` | `pzcorebus_config` 構造体。パラメータ、派生値（`data_size`、`max_data_size`、`byte_enable_width`、`max_burst_length`）、各信号の幅と位置（`mcmd_info`、`mdata_info`、`sresp_info`） |
| `IS_CSR`、`IS_MEM`、`IS_MEM_H` | プロファイルの判定 |
| `pzcorebus_mcmd`、`pzcorebus_mid`、`pzcorebus_maddr`、... | 各信号の型 |
| `pzcorebus_mlength_unpacked` | 展開した長さ（0 から `max_length` まで）の型 |
| `pzcorebus_mburst_length` | バースト長の型 |
| `pzcorebus_sresp_size`、`pzcorebus_sresp_offset` | レスポンスのユニット数と位置の型（MEMORY_H） |
| `pzcorebus_bundled_mcmd`、`pzcorebus_bundled_mdata`、`pzcorebus_bundled_sresp` | 各チャネルのペイロードをまとめた構造体 |
| `pzcorebus_packed_mcmd`、`pzcorebus_packed_mdata`、`pzcorebus_packed_sresp` | 各チャネルのペイロードを、使う信号だけ詰めたビット列の型 |

- 幅が 0 の信号（例：`request_info_width` が 0 のときの `minfo`）の型は、1 ビットになります。値に意味はありません。
- 詰めたビット列（packed）では、幅が 0 の信号は場所をとりません。

## 3. interface を作る

```veryl
inst bus_if: pzcorebus_if::<MEM_BUS_PKG>;
```

コマンドとライトデータだけ、またはレスポンスだけを扱うときは、`pzcorebus_mreq_if::<PKG>` と `pzcorebus_sresp_if::<PKG>` を使います。`pzcorebus_if` は、この 2 つを mixin したものです。

CSR では、コマンドチャネルのライトデータを、ライトデータチャネルと同じ名前の信号（`mdata`、`mdata_byteen`）で運びます。CSR の `mdata_valid`、`sdata_accept`、`mdata_last` は使いません。

`pzcorebus_if` を `pzcorebus_mreq_if` や `pzcorebus_sresp_if` につなぐには、modport どうしを `<>` で接続します。

```veryl
inst s_mreq_if : pzcorebus_mreq_if::<PKG> ;
inst s_sresp_if: pzcorebus_sresp_if::<PKG>;

always_comb {
  slave_if <> s_mreq_if.master_mreq;
}

always_comb {
  slave_if <> s_sresp_if.master_sresp;
}
```

## 4. modport

| interface | modport | 内容 |
|---|---|---|
| `pzcorebus_mreq_if` | `master_mcmd` / `slave_mcmd` | コマンドチャネル（CSR ではライトデータも） |
| | `master_mdata` / `slave_mdata` | ライトデータチャネル |
| | `master_mreq` / `slave_mreq` | コマンドチャネルとライトデータチャネル |
| `pzcorebus_sresp_if` | `master_sresp` / `slave_sresp` | レスポンスチャネル |
| `pzcorebus_if` | `master` / `slave` | すべてのチャネル |
| | `monitor` | すべての信号を入力として見る |

- `master_*` はバスのマスタ側（リクエストを出し、レスポンスを受ける側）、`slave_*` はスレーブ側です。
- モジュールのポートは、`slave_if: modport pzcorebus_if::<PKG>::slave` のように、interface の型と modport で宣言します。
- `slave` 側の modport からはペイロードを読む関数（`get_mcmd()` など）を、`master` 側の modport からはペイロードを書く関数（`put_mcmd()` など）を使えます。

## 5. interface の関数

interface のインスタンス、または modport を通して呼べる関数です（例：`bus_if.mcmd_ack()`）。modport を通す場合、どの modport で使えるかは、interface の定義を参照してください。

### 5.1 ハンドシェイク

| 関数 | 値 |
|---|---|
| `mcmd_ack()` | `mcmd_valid && scmd_accept` |
| `mcmd_posted_ack()`、`mcmd_non_posted_ack()` | posted / non-posted のコマンドの転送 |
| `mcmd_no_data_ack()`、`mcmd_with_data_ack()` | ライトデータなし / ありのコマンドの転送 |
| `mcmd_posted_valid()`、`mcmd_non_posted_valid()`、`mcmd_no_data_valid()`、`mcmd_with_data_valid()` | 同じ条件の valid |
| `mdata_ack()` | `mdata_valid && sdata_accept`（メモリバスのみ） |
| `mdata_last_ack()` | ライトデータの最後のビートの転送 |
| `sresp_ack()` | `sresp_valid && mresp_accept` |
| `sresp_no_data_ack()`、`sresp_with_data_ack()` | データなし / 付きのレスポンスの転送 |
| `sresp_last_ack()` | レスポンスの最後のビートの転送（`sresp_last[0]`。CSR では毎ビート） |
| `sresp_sublast_ack()` | サブレスポンスの最後のビートの転送（`sresp_last` の最上位ビット。CSR では毎ビート） |

### 5.2 コマンドの判定

| 関数 | 値 |
|---|---|
| `mcmd_kind()` | コマンドの種類（`mcmd[2:0]`） |
| `is_mcmd_posted()`、`is_mcmd_non_posted()` | posted / non-posted のコマンドか |
| `is_mcmd_no_data()`、`is_mcmd_with_data()` | ライトデータを伴わない / 伴うコマンドか |
| `is_mcmd_read()` | `READ` か |
| `is_mcmd_write()` | 書き込みか。CSR は `WRITE`、`WRITE_NP`、`BROADCAST`。メモリバスは `WRITE`、`WRITE_NP` |
| `is_mcmd_broadcast()` | CSR の `BROADCAST` か |
| `is_mcmd_atomic()`、`is_mcmd_message()` | メモリバスの atomic、message か |
| `is_mcmd_with_response_data()` | データ付きのレスポンスが返るコマンドか（`READ`、`ATOMIC_NP`） |
| `is_sresp_no_data()`、`is_sresp_with_data()` | データなし / 付きのレスポンスか |

### 5.3 長さ

| 関数 | 値 |
|---|---|
| `get_mlength_unpacked()` | 長さ。CSR は 1、message は 0、`mlength` が 0 なら `max_length` |
| `get_mlength_aligned()` | 最初のビートの先頭から数えたユニット数（長さ + offset） |
| `get_mburst_length()` | バースト長 |
| `get_sresp_length()` | レスポンスが運ぶユニット数。`READ` と atomic は長さ、ほかは `data_size`（`pzcorebus_if` のみ） |
| `get_sresp_offset()` | MEMORY_H の `READ` で、`max_data_size` の中の先頭ユニットの位置。ほかは 0（`pzcorebus_if` のみ） |

### 5.4 ペイロードの読み書き

| 関数 | 内容 |
|---|---|
| `get_mcmd()` / `put_mcmd()` | コマンドチャネルのペイロードを `pzcorebus_bundled_mcmd` で読む / 書く。CSR 以外では `mdata` と `mdata_byteen` を含まない |
| `get_mdata()` / `put_mdata()` | ライトデータチャネルのペイロードを `pzcorebus_bundled_mdata` で読む / 書く（メモリバスのみ） |
| `get_sresp()` / `put_sresp()` | レスポンスチャネルのペイロードを `pzcorebus_bundled_sresp` で読む / 書く |
| `get_packed_mcmd()` / `put_packed_mcmd()` | コマンドチャネルのペイロードを `pzcorebus_packed_mcmd` で読む / 書く |
| `get_packed_mdata()` / `put_packed_mdata()` | ライトデータチャネルのペイロードを `pzcorebus_packed_mdata` で読む / 書く |
| `get_packed_sresp()` / `put_packed_sresp()` | レスポンスチャネルのペイロードを `pzcorebus_packed_sresp` で読む / 書く |

## 6. まとめた形と詰めた形

チャネルのペイロードは、用途に応じて 2 つの形で取り出せます。

- **まとめた形**（`pzcorebus_bundled_*`）：各信号をフィールドにもつ構造体です。ペイロードの一部を書き換えて、次の interface に渡すときに使います。

  ```veryl
  var mcmd: PKG::pzcorebus_bundled_mcmd;
  always_comb {
    mcmd     = slave_if.get_mcmd();
    mcmd.mid = new_id;
    master_if.put_mcmd(mcmd);
  }
  ```

- **詰めた形**（`pzcorebus_packed_*`）：使う信号だけを詰めたビット列です。FIFO やスライサに通すときに使います。保持するビット数を最小にできます。

## 7. 複数のバスを束ねる

`pzcorebus_bundled_if::<PKG, N_MREQ, N_SRESP>` は、複数のバスの信号を配列で持つ interface です。

- コマンドチャネルとライトデータチャネルの信号（`scmd_accept`、`mcmd_valid`、`mcmd`、`mid`、`maddr`、`mlength`、`mparam`、`minfo`、`sdata_accept`、`mdata_valid`、`mdata`、`mdata_byteen`、`mdata_last`）を、要素数 `N_MREQ` の配列で持ちます。
- レスポンスチャネルの信号（`mresp_accept`、`sresp_valid`、`sresp`、`sid`、`serror`、`sdata`、`sinfo`、`sresp_uniten`、`sresp_last`）を、要素数 `N_SRESP` の配列で持ちます。
- modport は `master` と `slave` です。向きは `pzcorebus_if` の `master` / `slave` と同じです。

`pzcorebus_mreq_if` / `pzcorebus_sresp_if` の配列との変換には、次のモジュールを使います（[modules/common.md](modules/common.md)）。

- `pzcorebus_if_bundler`：`pzcorebus_mreq_if` と `pzcorebus_sresp_if` の配列を、`pzcorebus_bundled_if` にまとめます。
- `pzcorebus_if_unbundler`：`pzcorebus_bundled_if` を、`pzcorebus_mreq_if` と `pzcorebus_sresp_if` の配列に戻します。
