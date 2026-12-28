# WebProof 形式検証と照合の対応表

照合コンパイラ: `emela 0.29.2+aa404b0` / Lean 4.37.0（`autoImplicit = false`、`warningAsError = true`、外部依存なし）。

## 検証サマリ

| 領域 | 照合入力数 | JS 検出誤実装 |
| --- | ---: | ---: |
| `Limit.check_window` | 280 | 2 |
| `Page.page_bounds` | 329 | 2 |
| `Router.normalize_segments` | 111 | 3 |
| `Router.resolve` | 238 | 3 |
| **合計** | **958** | **10** |

監査済み公開定理数: **39**（使用公理: `Classical.choice`、`Quot.sound`、`propext` のみ）。

## 公開定理一覧

| 定理 | 場所 |
| --- | --- |
| `WebProof.check_window_active_allow` | [verification/WebProof/RateLimit.lean:66](../verification/WebProof/RateLimit.lean#L66) |
| `WebProof.check_window_active_deny` | [verification/WebProof/RateLimit.lean:93](../verification/WebProof/RateLimit.lean#L93) |
| `WebProof.check_window_bounds` | [verification/WebProof/RateLimit.lean:118](../verification/WebProof/RateLimit.lean#L118) |
| `WebProof.check_window_i32_no_overflow` | [verification/WebProof/RateLimit.lean:150](../verification/WebProof/RateLimit.lean#L150) |
| `WebProof.check_window_invalid` | [verification/WebProof/RateLimit.lean:13](../verification/WebProof/RateLimit.lean#L13) |
| `WebProof.check_window_reset_elapsed` | [verification/WebProof/RateLimit.lean:44](../verification/WebProof/RateLimit.lean#L44) |
| `WebProof.check_window_reset_negative_or_rollback` | [verification/WebProof/RateLimit.lean:24](../verification/WebProof/RateLimit.lean#L24) |
| `WebProof.match_pattern_isSome_iff` | [verification/WebProof/Router.lean:137](../verification/WebProof/Router.lean#L137) |
| `WebProof.match_pattern_length` | [verification/WebProof/Router.lean:60](../verification/WebProof/Router.lean#L60) |
| `WebProof.match_pattern_literal_sound` | [verification/WebProof/Router.lean:99](../verification/WebProof/Router.lean#L99) |
| `WebProof.match_pattern_mount_prefix` | [verification/WebProof/Router.lean:289](../verification/WebProof/Router.lean#L289) |
| `WebProof.match_pattern_param_captured` | [verification/WebProof/Router.lean:225](../verification/WebProof/Router.lean#L225) |
| `WebProof.match_pattern_param_keys` | [verification/WebProof/Router.lean:271](../verification/WebProof/Router.lean#L271) |
| `WebProof.normalize_append` | [verification/WebProof/Path.lean:192](../verification/WebProof/Path.lean#L192) |
| `WebProof.normalize_clean` | [verification/WebProof/Path.lean:162](../verification/WebProof/Path.lean#L162) |
| `WebProof.normalize_drops_empty` | [verification/WebProof/Path.lean:155](../verification/WebProof/Path.lean#L155) |
| `WebProof.normalize_first_unsafe` | [verification/WebProof/Path.lean:149](../verification/WebProof/Path.lean#L149) |
| `WebProof.normalize_idempotent` | [verification/WebProof/Path.lean:180](../verification/WebProof/Path.lean#L180) |
| `WebProof.normalize_rejects_dot` | [verification/WebProof/Path.lean:109](../verification/WebProof/Path.lean#L109) |
| `WebProof.normalize_rejects_dotdot` | [verification/WebProof/Path.lean:119](../verification/WebProof/Path.lean#L119) |
| `WebProof.normalize_rejects_traversal` | [verification/WebProof/Path.lean:130](../verification/WebProof/Path.lean#L130) |
| `WebProof.page_bounds_i32_no_overflow` | [verification/WebProof/Pagination.lean:266](../verification/WebProof/Pagination.lean#L266) |
| `WebProof.page_bounds_in_range` | [verification/WebProof/Pagination.lean:201](../verification/WebProof/Pagination.lean#L201) |
| `WebProof.page_bounds_invalid` | [verification/WebProof/Pagination.lean:118](../verification/WebProof/Pagination.lean#L118) |
| `WebProof.page_bounds_nav_flags` | [verification/WebProof/Pagination.lean:254](../verification/WebProof/Pagination.lean#L254) |
| `WebProof.page_bounds_past_end` | [verification/WebProof/Pagination.lean:233](../verification/WebProof/Pagination.lean#L233) |
| `WebProof.page_bounds_range` | [verification/WebProof/Pagination.lean:139](../verification/WebProof/Pagination.lean#L139) |
| `WebProof.page_bounds_total_pages_ceil` | [verification/WebProof/Pagination.lean:175](../verification/WebProof/Pagination.lean#L175) |
| `WebProof.page_bounds_total_pages_zero` | [verification/WebProof/Pagination.lean:163](../verification/WebProof/Pagination.lean#L163) |
| `WebProof.page_bounds_valid_ok` | [verification/WebProof/Pagination.lean:130](../verification/WebProof/Pagination.lean#L130) |
| `WebProof.resolve_first_match` | [verification/WebProof/Router.lean:402](../verification/WebProof/Router.lean#L402) |
| `WebProof.resolve_matched_iff` | [verification/WebProof/Router.lean:632](../verification/WebProof/Router.lean#L632) |
| `WebProof.resolve_matched_spec` | [verification/WebProof/Router.lean:387](../verification/WebProof/Router.lean#L387) |
| `WebProof.resolve_method_not_allowed_canonical` | [verification/WebProof/Router.lean:593](../verification/WebProof/Router.lean#L593) |
| `WebProof.resolve_method_not_allowed_iff` | [verification/WebProof/Router.lean:576](../verification/WebProof/Router.lean#L576) |
| `WebProof.resolve_mount_prefix` | [verification/WebProof/Router.lean:654](../verification/WebProof/Router.lean#L654) |
| `WebProof.resolve_not_found_iff` | [verification/WebProof/Router.lean:452](../verification/WebProof/Router.lean#L452) |
| `WebProof.unsafe_offset_overflow` | [verification/WebProof/Pagination.lean:308](../verification/WebProof/Pagination.lean#L308) |
| `WebProof.unsafe_window_end_overflow` | [verification/WebProof/RateLimit.lean:189](../verification/WebProof/RateLimit.lean#L189) |

## 意図的誤実装（Mutation）の検出記録

| 誤実装名 | 領域 | 検出キー | 正しい値 | 誤実装の値 |
| --- | --- | --- | --- | --- |
| `limit_off_by_one_elapsed` | `Limit.check_window` | `check_window 100 1 110 10 1` | `Ok true 0 0 110 1` | `Ok false 0 0 100 1` |
| `limit_wrong_retry_after` | `Limit.check_window` | `check_window 100 1 109 10 1` | `Ok false 0 1 100 1` | `Ok false 0 10 100 1` |
| `page_off_by_one_total_pages` | `Page.page_bounds` | `page_bounds 1 1 1` | `Ok 1 0 1 false false` | `Ok 2 0 1 false false` |
| `page_allow_zero_page` | `Page.page_bounds` | `page_bounds 0 0 1` | `InvalidPage 0 1 0` | `Ok 0 0 0 false false` |
| `router_allow_dotdot` | `Router.normalize_segments` | `normalize_segments [".."]` | `UnsafePath ..` | `[".."]` |
| `router_allow_encoded_slash` | `Router.normalize_segments` | `normalize_segments ["../secret"]` | `UnsafePath ../secret` | `["../secret"]` |
| `router_keep_empty` | `Router.normalize_segments` | `normalize_segments [""]` | `[]` | `[""]` |
| `router_skip_405` | `Router.resolve` | `resolve basic HEAD ["tasks"]` | `MethodNotAllowed GET,POST` | `NotFound` |
| `router_skip_first_route` | `Router.resolve` | `resolve basic POST ["tasks"]` | `Matched 0 []` | `Matched 2 []` |
| `router_literal_starts_with` | `Router.resolve` | `resolve basic GET ["healthx"]` | `NotFound` | `MethodNotAllowed HEAD` |
