# LambdaProlog Unified

Isabelle2026 で検証した単純型付き λProlog コア。Java 17 以上を用意し、このディレクトリで実行する。配布 JAR の動作確認には OpenJDK 21 を使った。

```sh
./lp both examples/family.lp 'ancestor alice X.'
./lp naive examples/hoas.lp 'of (lam (x\ x)) T.'
./lp wam examples/typed.lp 'apply child bob X.'
./lp both examples/family.lp 'P = parent, P bob X.'
./lp --mgu 'pi x\ F x = f x x.'
./lp --test
```

最初の問い合わせは順に `X = bob`、`X = clara`、`X = dana` を返す。`both` は両方のエンジンを走らせ、分枝ごとの型宣言、方程式、割り当て済みの全変数の残余引数型と代入像を順序も含め比較する。数学上の関数の外延的等しさを含むリスト全体の一致は HOL の定理 `identical` で保証する。

証明を読む場合は [HOHH の証明ガイド](Proof/README.md) を参照。論理と抽象機械の対応を、命題的断片・量化断片の直接翻訳、節の具体化と raising に関する条件付きの一般化、基礎 Horn 節による符号化に分けて説明する。

## 入力

* `lp naive|wam|both FILE QUERY [DEPTH]`。既定の探索深さは 128。空の継続を読む最後の 1 ステップを数える。`--batch` を QUERY の位置に渡すと標準入力を 1 行 1 問い合わせとして処理する。プログラムだけを標準入力から受け取るには FILE に `-` を渡す。
* 適用は左結合。ラムダは `x\ t`。論理変数は大文字または下線から始まり、単独の `_` は毎回新しい。事実、規則 `:-`、`true`、等号、連言 `,`、選言 `;`、`pi`、`sigma`、局所節 `(pi u\ p u :- q u) => g`、述語変数による原子呼出しを扱う。節頭は定数を先頭に置く。ラムダ束縛変数には de Bruijn 添字を用いる。
* 任意に `type p person -> o.` などの単相宣言を置ける。矢印は右結合で `o` が命題型。未指定の型は Scala がプログラムと問い合わせごとに一緒に推論し、未決定な型変数を `i` にする。自己適用等の循環型を拒否する。型の注釈を付けた AST は HOL から生成した `typecheck` で再検査する。バッチの異なる行をまたいで型変数を共有しない。
* `--mgu` は等式の連言と量化子を一つの同時単一化問題として同じ `backend` に渡す。型不一致、パターン外、解なし、主解を区別する。インタプリタは等式と節適用のたびに制約を追加して検査する。出力の `_Gk` は残余変数で、同じ番号は同じ未知量を指す。表示は βη 短正規形。

## 診断と終了コード

等式または節頭の照合で Miller パターン外の制約を検出すると、その分枝の実行を打ち切る。独立した分枝の解は順番と重複を保って標準出力へ出し、違反した方程式を標準エラー出力へ出す。エラーを伴う解の一覧は部分的な結果として扱う。CLI は同じ問い合わせ内で同文の診断を 1 回にまとめる。

```sh
./lp both /dev/null 'F a = b.'
# Error: Miller pattern violation: F a = b
#   Each logic variable must be applied only to distinct bound variables.

./lp both /dev/null 'F a = b ; F = (x\ b).'
# 標準出力に F = (x0\ b)、標準エラー出力に上記の診断が出る。終了コードは 3。

./lp both /dev/null 'F = (x\ b), F a = b.'
# F = (x0\ b)
```

| 終了コード | 意味 |
|---|---|
| 0 | 探索完了。論理的失敗のときは `no answer`、同時単一化の失敗は `no unifier` |
| 2 | 入力・型検査・ファイルのエラー |
| 3 | Miller パターン違反。単独の `--mgu` にも適用 |
| 4 | 探索深さに達した未処理の分枝がある |

`--batch` はパターン違反や深さ超過の後も次の行を処理する。両方がある場合は 3 を優先する。構文エラーや型エラーは 2 で停止する。

判定は探索中に実際に検査した制約が対象。表示は値の伝播と raising を経た方程式の βη 短正規形で、局所変数には新しい名前を付ける。`--mgu` では全式を同時に検査し、違反が複数ある場合は制約ストアの先頭側から 1 件を報告する。

## 証明の対象

`C` は定数の型環境、`P` は節列、`X` は問い合わせ変数の型列、`g` はゴール。状態 `St Z Q gs` は割り当て済みの論理変数の型列、蓄積した型付き方程式、継続を持つ。実行時の大域コードは定数が偶数、論理変数が `meta i = 2*i+1`。局所固有変数とラムダ束縛変数はその内側の文脈を占める。変数導入時に可視な固有変数だけを明示的に引数にする raising により、外の論理変数へ内側の固有変数が漏れるのを防ぐ。

`Logic/Operational.thy` の `move` は深さ制限を持たない左端選択の関係。`proves C P X g Z Q` は静的型付け、初期状態から空の継続までの有限遷移列、最終制約の `viable` を要求する。`viable` は型付け、型付き Miller パターンとしての表示可能性、定数の型を保つ環境での βη 解の存在から成る。実装の戻り値や探索の命令列を参照しない。解の定義 `rawSol` は同時代入の型と各等式の βη 同値で与える。

先行制約の全解に共通な、論理変数を含まない正規形を新しい方程式に伝播する。このため `P = parent, P bob X` の後半や、HOAS の `cbn` 例のように関数の値が既に確定した適用も処理できる。`forced_iff` が MGU からの計算を正当化し、`propagation_exact` が新しい等式と先行制約を合わせた解集合の保存を示す。

| 理論 | 主な定理と役割 |
|---|---|
| Core, Typing | 単純型付き λ 計算、βη 正規化、型付きパターン単一化と最汎性。`runTyped_principal`, `runTyped_complete` |
| Backend/Static | `infer_iff`, `goal_iff`, `typecheck_iff` で型検査と独立な帰納的型付けの同値を証明 |
| Backend/Guard, Store | `pattern_guard`, `backend_ok`, `backend_complete`, `consistent`。共通の実行関数は `backend` |
| Backend/Scope, Logic/Preservation | `render_type`, `step_preservation`, `reachable_safe`。束縛環境、局所節、継続、制約の型を保存 |
| Logic/Operational, Search | `step_sound`, `step_complete`, `interpreter_sound`, `interpreter_complete` |
| Logic/Index, Bytecode, Machine | `emits`, `lockstep`, `stack_correct`, `identical`。項のスタック命令、述語トライ、選択点スタックと深さごとの解リストの一致 |
| Logic/Diagnostics | `pattern_error_sound`, `pattern_error_exact`。診断対象の方程式の健全性と制約ストアに対する検出の完全性 |
| Logic/Reporting | `reported_sound`, `reported_exact`, `identical_reports`, `answers_preserved`。探索中に検査した制約との対応、診断列の一致、解リストの保存 |
| Logic/Unified | `wam_sound`, `wam_complete`, `end_to_end_iff`, `end_to_end_factor`, `visible_typed`, `visible_factor`, `vm_safe` と Scala 出力 |
| [Proof](Proof/README.md) | 高階直観主義論理の uniformization、コアの一様証明、命題的断片・一階量化断片・高階パターン断片での LJ と抽象機械の成功の同値 |

CLI は `reportNaive` と `reportWam` を使う。両関数は同じ深さで同じ順序の成功と診断を返す。ここから `successes` で成功だけを取り出すと、元の `executeNaive` と `executeWam` の解リストにそれぞれ一致する。

`executeNaive` と `executeWam` が返す要素は `(Z,Q,K,m)`。分枝の残余変数の引数型を K、主代入を m とする。どの出力にも対応する成功導出があり、m はその分枝の全方程式に対する型付き MGU である。逆に各成功導出にはある k があり、すべての n ≥ k で両エンジンが対応する主解を返す。任意の意味論的解 s は、ある型付き代入 d を使って全 i で `s i ≃ parS 0 d (m i)` と因数分解できる。同じ主張を問い合わせ変数の正規化された表示用リスト `visible X m` についても証明した。複数の節から得た分枝をまとめて単一の MGU が存在すると主張するものではない。

## 適用範囲と実装上の制限

* 完全性は上記の操作意味論に対する有限成功の列挙について成り立つ。再帰プログラム一般の停止は仮定しない。単一化に燃料は使わない。探索深さを固定したときの空リストは反証にならない。
* 入力が型付きでも、値の伝播後に Miller パターンから外れる制約の分枝は進まない。例えば `F a = b` には一般の高階単一化なら解があるが、ここではパターン外になる。部分的に未解決の関数への適用や、後続のゴールで初めて解消される非パターン制約を遅延する機構は含めていない。
* この版では旧エンジンと旧単一化経路を同梱していない。WAM は不変データを使う関数型の命令機械で、定数述語は述語別のトライ、動的な原子呼出しは節列全体から候補を取る。旧版の第一引数索引は使わない。分枝の制約全体を再処理するため、速度やメモリ消費の優位は主張しない。両エンジンともメモリと JVM のスタックには現実の上限がある。
* 検証境界は型注釈付き AST と型環境から正規形の解リストまで。手書きの字句解析、構文解析、注釈を補う単相型推論、文字列表示、Scala コンパイラと JVM は HOL の証明対象外。対象言語はここで定めた λProlog コアで、Elpi 全機能との同値性を対象にしていない。

## 再検証

| 目的 | コマンド |
|---|---|
| ソース監査と配布 JAR の回帰テスト | `./verification/check.sh` |
| 上記に全 Isabelle セッションの増分検証を含める | `./verification/check.sh --full` |
| 全セッションを検証し Scala を再生成・コンパイルしてテスト | `./rebuild.sh` |
| 既存の生成コードからコンパイルしてテスト | `./rebuild.sh --scala-only` |
| 配布時点のファイルと照合 | `sha256sum -c verification/SHA256SUMS` |

Isabelle が PATH にない場合は環境変数 `ISABELLE` に実行ファイルを指定する。
クリーンビルドと主要定理のオラクル依存の監査結果は次の手順で確認できる。

```sh
isabelle build -c -e -D . -o threads=5 -v
isabelle build_log -v LP_Search | grep 'Verified .*oracle'
isabelle build_log -v LP_HOHH | grep 'no oracle dependencies'
```

`Logic/Unified.thy` と `Proof/` の ML ブロックは `Thm_Deps.all_oracles` で
主要定理の推移的な依存関係を調べる。`verification/*.log` は配布 JAR 作成時の記録で、
その後追加された証明の検証には `--full` を使う。

再コンパイルには Isabelle2026 同梱の Scala と JDK を用いる。
`Logic/generated/code/LP.scala` は `export_code` の出力で、これと `src/Main.scala`、
`src/Tests.scala` を `lib/lp.jar` にコンパイルする。生成コードの部分関数 `nth` と、
大文字小文字だけが違うクラス名について警告が出る。クラスは JAR に直接出力する。
