# emela-web

Emela 0.29.3 向けの、Lean 4.37.0 で中核不変条件を形式検証した軽量バックエンド・Web フレームワーク（`module = "Web"`）です。

コア Pome は `Std.*` と `../emela-ai/data` のみに依存しており、JS・Native・Wasm の 3 ターゲットで動作します。Bun / `emela-x/sql` / `emela-x/platform-bun` を使う SQLite アダプタは `examples/bun-sqlite/` に分離しています。

## 構成

| ディレクトリ / ファイル | 内容 |
| --- | --- |
| [Pome.toml](Pome.toml) | コアパッケージ定義（`github.com/Nyanziba/emela-web`, `module = "Web"`） |
| [src/lib.emel](src/lib.emel) | `Web`: レスポンス生成（text / JSON / JSON Lines / 204）、RFC 9457 Problem Details（`Problem`, `FieldError`, `HttpError`）、`catch_http_errors`、`read_json` / `read_jsonl`、クエリ・ヘッダ取得、`format_allow`、CORS |
| [src/router.emel](src/router.emel) | `Web.Router`: パス正規化（`.` / `..` 拒否）、パターン解析・照合、決定的ルーティング（`resolve`）、405 `Allow`、純粋 `Route` / `dispatch`、エフェクト付きハンドラ向け `with_path`、ミドルウェア合成 |
| [src/page.emel](src/page.emel) | `Web.Page`: 符号付き 32bit `Int` でオーバーフローしないページネーション境界計算 `page_bounds`、`slice_array`（`Data.slice_exact` 利用）、`slice_list`、`batch_ranges`（`Data.chunk_ranges` 利用） |
| [src/limit.emel](src/limit.emel) | `Web.Limit`: オーバーフロー安全な固定窓レート制限 `check_window`、`RateLimiter` エフェクト / `StateRateLimiter`、`rate_limit_middleware`、Semaphore 同時実行数制限、`Task.timeout` ラッパ |
| [src/auth.emel](src/auth.emel) | `Web.Auth`: Bearer トークン解析、`Auth` エフェクト / `TestAuth`、`authenticate`、`require_role`（401 / 403） |
| [src/log.emel](src/log.emel) | `Web.Log`: 構造化 JSON Lines ロギング（`Logger` エフェクト / `ConsoleLogger` / `TestLogger`、`info` / `warn` / `log_error`、`request_logger`） |
| [src/test_client.emel](src/test_client.emel) | `Web.TestClient`: インメモリテストクライアント（`send`, `get`, `post_json`, `post_jsonl`, `with_bearer`, `decode_json`, `decode_problem`） |
| [cards.json](cards.json) | AI 検索・`--brief`・`--proof` 用の関数カード（73 関数、日本語/英語タグ、`call:` ヒント） |
| [api](api) / [tools/api_web.py](tools/api_web.py) | `emela-ai/tools` を再利用する API 検索・構造化診断 CLI |
| [check](check) / [verification/verify_impl.py](verification/verify_impl.py)（ラッパ: [tools/verify_web.py](tools/verify_web.py)） | テスト・Lean 検証・差分照合・10 Mutation 検出ランナー（`evidence.snapshot` のハッシュ対象内に配置） |
| [verification/](verification/) | Lean 4.37.0 証明群（`WebProof`）および 3 ターゲット差分照合ランナー |
| [bench/web_tasks.json](bench/web_tasks.json) / [tools/eval_web.py](tools/eval_web.py) | 6 課題評価ハーネス（現在は `--verify-ref` で 12/12 参照解通過を確認済み。複数モデルの生成比較結果は未収録。未信頼コードの採点には OS レベルの隔離が必要） |
| [examples/std-server/](examples/std-server/) | `Std.Http.serve` 単体動作サンプル（CRUD / ファイル永続化 / 認証 / レート制限 / ロギング / JSONL 入出力） |
| [examples/bun-sqlite/](examples/bun-sqlite/) | Bun + `emela-x/sql` + `emela-x/platform-bun` SQLite アダプタサンプル |

## 形式検証の対象

`verification/` の Lean 4.37.0 モデル `WebProof` で以下 4 関数の中核性質（計 **39 定理**）を証明し、Emela 実装（`js` / `native` / `wasm`）と **958 ケース**（各ターゲット完全一致）で差分照合・**10 種**の意図的誤実装（Mutation）の検出を行います。

| 対象関数 | 定理数 | 照合入力数 | JS 検出誤実装 |
| --- | ---: | ---: | ---: |
| `Web.Router.normalize_segments` | 8 | 111 | 3 |
| `Web.Router.resolve` | 13 | 238 | 3 |
| `Web.Page.page_bounds` | 10 | 329 | 2 |
| `Web.Limit.check_window` | 8 | 280 | 2 |
| **合計** | **39** | **958** | **10** |

検証済み実績: コアテスト **16/16** × 3 ターゲット（`js` / `native` / `wasm`）、`std-server` **2/2** × 3 ターゲット、`bun-sqlite` **1/1**（`js`）、`leanchecker --fresh WebProof` 通過、Python ツールテスト **8/8**、`eval_web.py --verify-ref` **12/12**。詳細は [docs/PROOFS.md](docs/PROOFS.md)（`./check --fresh --mutations --record` で生成）を参照してください。

## 前提環境

- Emela `0.29.3`（`export PATH="$HOME/.emela/bin:$PATH"`）
- Lean `4.37.0`（`lake` / `leanchecker`）
- Python `>= 3.11`（標準ライブラリ `tomllib` を利用。この環境の既定 `python3` は `3.15.0`）
- Node.js `24`（`examples/std-server` ライブ起動・テスト実行）
- Bun `>= 1.4.3`（`examples/bun-sqlite` ライブ起動時のみ。この環境は `1.3.5` のため未起動）

## コマンド

### テストと検証

```sh
# 高速チェック（Python テスト、fmt、check、JS テスト、eval_web --verify-ref）
./check --quick

# フル検証（js/native/wasm テスト、Lean ビルド・leanchecker --fresh、差分照合、8 Mutation、記録）
./check --fresh --mutations --record

# コア Pome の個別ターゲット実行
emela fmt --check && emela check
emela test --target js
emela test --target native
emela test --target wasm
```

### AI 向け API 検索・診断 CLI

```sh
./api ページネーション --hint
./api Web.read_json --brief
./api Web.Page.page_bounds --proof
./api Web.Router.resolve --proof
./api Web.Limit.check_window --proof
./api check - --json < handler.emel
```

### 6 課題ベンチマーク参照解チェック

```sh
python3 -B tools/eval_web.py --verify-ref
```

## サンプルサーバー

### `examples/std-server`（Node.js 24 でライブ起動確認済み）

```sh
cd examples/std-server
emela test --target js
emela test --target native
emela test --target wasm

# ライブ HTTP 起動（Node.js 24 で EMELA_WEB_STATE_FILE 永続化・POST/GET/PUT/DELETE・レート制限減算・..%2F 400・401 www-authenticate を確認済み）
EMELA_WEB_STATE_FILE=/tmp/std-server-state.json PORT=18789 emela run --target js
```

`examples/std-server` は `TestClock` / `TestAuth` / `TestLogger` / `TestFileSystem` を使った **2/2** テスト（CRUD 全体＋リクエストを跨ぐ永続化・レート制限減算）が 3 ターゲットすべてで通過します。

### `examples/bun-sqlite`

```sh
cd examples/bun-sqlite
emela fmt --check && emela check
emela test --target js   # TestSql により 1/1 通過（emela-x/platform-bun 内に既知の W4001 警告 1 件）
```

> **補足**: この環境の Bun は `1.3.5` であり、Emela 0.29.2 の JS ホストは **Bun >= 1.4.3** を要求します（`E9101`）。そのため、`EMELA_JS_HOST=bun emela run` によるライブ起動はこの環境では未実行です。Bun 1.4.3 以上を用意して実行してください。

## 設計上の注意

- エフェクトを伴うハンドラ（`State` / `Auth` / `RateLimiter` / `Sql` など）では、純粋な `Router.Route`（`fails {} uses {}`）ではなく `Router.with_path` + `Router.resolve` を直接使います。
- `Web.read_json` / `Web.read_jsonl` / `Web.TestClient.decode_json` などのジェネリック関数は、`[Int]` のような明示型引数を書かずに左辺の型注釈で推論させます（例: `body: NewTask = Web.read_json(req)`）。
- `Web.Router.normalize_segments` の形式検証対象はデコード済みセグメント列 `List[String]`（`.`・`..`・`/`・`\` 拒否）であり、ファイルシステムのシンボリックリンク解決やリバースプロキシ側の事前正規化は範囲外です。
- `Web.Limit.StateRateLimiter` の初期状態には `Web.Limit.empty_store()` を使います（`Int64` 起点で 2038 年以降の折り返しを回避し、64 件超で期限切れキーを掃除）。
- `Web.Problem` は RFC 9457 の `"type"` キーで `type_uri` をエンコードし、401 応答には `www-authenticate: Bearer` を付与します。
- `Web.apply_cors` は `Origin` と `Access-Control-Request-Method` の両方を持つ `OPTIONS` のみ 204 preflight 応答し、ヘッダは `Web.set_header` で重複なく置換します。
- `Web.Auth.parse_bearer` は RFC 6750 §2.1 の `b64token` 構文を厳密検査し、重複 `Authorization` ヘッダを拒否します。
