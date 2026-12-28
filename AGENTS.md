# AGENTS.md — emela-web AI Authoring Checklist

`emela-web`（`module = "Web"`）を使って Emela 0.29.2 のバックエンドハンドラを書くときの手順です。

## 1. 先に API と検証範囲を確認する

- 用途検索: `./api <キーワード> --hint`（日本語・英語どちらでも可）
- 最小仕様と呼び出し例: `./api <関数名> --brief`
- 形式検証の確認: `./api <関数名> --proof`
  - 証明済み: `Web.Router.normalize_segments`, `Web.Router.resolve`, `Web.Page.page_bounds`, `Web.Limit.check_window`

## 2. 書き方の必須ルール

- **ジェネリック呼び出しでは明示型引数 `[Type]` を書かない**（`E1109` になる）:
  - OK: `body: CreateUser = Web.read_json(req)`
  - OK: `rows: List[Item] = Web.read_jsonl(req)`
  - OK: `page: PageResult[Task] = TestClient.decode_json(res)`
  - NG: `Web.read_json[CreateUser](req)`
- **エフェクト付きルートは `Router.with_path` + `Router.resolve` を使う**:
  - `Router.Route` の `action` は純粋関数（`fails {} uses {}`）専用。
  - `State` / `Auth` / `RateLimiter` / `Sql` を使う場合は `Router.with_path(req, |path| Router.resolve(specs, req.method, path) match { ... })` を使う。
- **手書きせず既存の検証済み関数を使う**:
  - パス正規化・ルーティング・405 `Allow`: `Web.Router.with_path`, `Web.Router.resolve`, `Web.method_not_allowed`
  - ページネーション境界（Int32 オーバーフロー安全）: `Web.Page.page_bounds`, `Web.Page.slice_array`, `Web.Page.slice_list`
  - 固定窓レート制限（Int32 オーバーフロー安全）: `Web.Limit.check_window`, `Web.Limit.rate_limit_middleware`
  - 区間分割・検証: `Data.check_ranges`, `Data.chunk_ranges`, `Data.slice_exact`
- **エラー応答は RFC 9457 Problem Details に統一する**:
  - ハンドラを `Web.catch_http_errors(|| ...)` で包み、`bad_request` / `unauthorized` / `forbidden` / `not_found` / `conflict` / `unprocessable` を使う。
  - `Problem` は標準 `"type"` キーで `type_uri` を JSON 化し、401 応答には自動で `www-authenticate: Bearer` を付与する。
  - 予約語（`handler`, `error`, `loop`）を識別子に使わない。ログのエラー関数名は `Web.Log.log_error`。
- **運用ヘルパの規約**:
  - `Web.Limit.StateRateLimiter` の初期状態には `Map.empty()` ではなく `Web.Limit.empty_store()`（`RateLimitStore`、`Int64` 起点＋期限切れ掃除）を使う。
  - ヘッダの上書き（重複防止）には `Web.with_header` ではなく `Web.set_header` を使う。
  - `Web.Auth.parse_bearer` / `bearer_token` は RFC 6750 §2.1 `b64token` を厳密検査し、重複 `Authorization` ヘッダ・NBSP・カンマ・余分な空白・非 ASCII を拒否する。
  - `Web.apply_cors` は `Origin` と `Access-Control-Request-Method` を両方持つ `OPTIONS` のみを preflight（204）として扱う。
  - `Web.Router.mount` はリテラルプレフィックス専用（`:param` を解析しない）。
- **Emela 0.29.2 の構文注意点**:
  - `import Mod as Alias` と `(expr: Type)` キャストは非対応。
  - 行頭の `||` はゼロ引数ラムダ扱いになるため、論理 OR の `||` は前行末に置くか括弧で囲む。
  - `Std.State.{State}` / `Std.Map.{Map}` を明示インポートし、`Response.add_header` が重複ヘッダを追記する点に注意する。
  - 非 `suspend` エフェクトのハンドラ操作には `resume` を書かず、フィールド付きハンドラは `init(...) { Self(...) }` を定義する。

## 3. 提出前チェック

1. 構造化診断: `./api check - --json < file.emel`（`E1109` の `explicit_type_args` が出たら型引数を削除して左辺型注釈へ）
2. テスト・整形・型検査: `./check --quick`
3. 証明・3 ターゲット・Mutation を触った場合: `./check --fresh --mutations --record`
4. `emela-ai` / `emela-data` / `emela-x` は読み取り専用として扱う。
