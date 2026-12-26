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

CLI は `reportNaive` と `reportWam` を使う。両関数は同じ深さで同じ順序の成功と診断を返す。ここから `successes` で成功だけを取り出すと、元の `executeNaive` と `executeWam` の解リストにそれぞれ一致する。

`executeNaive` と `executeWam` が返す要素は `(Z,Q,K,m)`。分枝の残余変数の引数型を K、主代入を m とする。どの出力にも対応する成功導出があり、m はその分枝の全方程式に対する型付き MGU である。逆に各成功導出にはある k があり、すべての n ≥ k で両エンジンが対応する主解を返す。任意の意味論的解 s は、ある型付き代入 d を使って全 i で `s i ≃ parS 0 d (m i)` と因数分解できる。同じ主張を問い合わせ変数の正規化された表示用リスト `visible X m` についても証明した。複数の節から得た分枝をまとめて単一の MGU が存在すると主張するものではない。

## 適用範囲と実装上の制限

* 完全性は上記の操作意味論に対する有限成功の列挙について成り立つ。再帰プログラム一般の停止は仮定しない。単一化に燃料は使わない。探索深さを固定したときの空リストは反証にならない。
* 入力が型付きでも、値の伝播後に Miller パターンから外れる制約の分枝は進まない。例えば `F a = b` には一般の高階単一化なら解があるが、ここではパターン外になる。部分的に未解決の関数への適用や、後続のゴールで初めて解消される非パターン制約を遅延する機構は含めていない。
* この版では旧エンジンと旧単一化経路を同梱していない。WAM は不変データを使う関数型の命令機械で、定数述語は述語別のトライ、動的な原子呼出しは節列全体から候補を取る。旧版の第一引数索引は使わない。分枝の制約全体を再処理するため、速度やメモリ消費の優位は主張しない。両エンジンともメモリと JVM のスタックには現実の上限がある。
* 検証境界は型注釈付き AST と型環境から正規形の解リストまで。手書きの字句解析、構文解析、注釈を補う単相型推論、文字列表示、Scala コンパイラと JVM は HOL の証明対象外。対象言語はここで定めた λProlog コアで、Elpi 全機能との同値性を対象にしていない。

## 再検証

```sh
./verification/check.sh
isabelle build -c -e -D . -o threads=5 -v
isabelle build_log -v LP_Search | grep 'Verified .*oracle'
ISABELLE="$(command -v isabelle)" ./rebuild.sh --scala-only
```

`./rebuild.sh` 単体で通常の増分ビルド、コード生成、コンパイル、テストまで行う。Isabelle2026 同梱の Scala と JDK を用いる。配布物の `Logic/generated/code/LP.scala` は `export_code` の出力そのもの。`lib/lp.jar` はこれと `src/Main.scala`、`src/Tests.scala` をコンパイルしたもの。コンパイラは生成コードの部分関数 `nth` と、大文字小文字だけが違うクラス名について警告を出す。クラスをファイルシステムに個別に展開せず JAR に出力している。

`verification` にクリーンビルド、監査、Scala コンパイル、実行のログと SHA-256 一覧を収録した。監査は `Logic/Unified.thy` の ML ブロックで主要定理群の推移的依存関係を `Thm_Deps.all_oracles` で調べる。証明の省略や追加公理を導入していない。

## HOHH コアとの対応（LP_HOHH）

`isabelle build -d . LP_HOHH` で [Proof/HOHH.thy](Proof/HOHH.thy) を検証する。
`uniform` は単相の局所節・原子呼出し・等号を持つこのコアの uniform proof 判断。
`hh` の連言規則は左右の部分証明を要求し、含意規則は局所節を仮定に加える。
全称導入では固有変数を導入し、存在導入と節の具体化では可視な固有変数上に
raising した証人を型付き同時代入 s から読む。通常の判断では等式と節頭を
代入後の βη 同値で判定し、補助注釈は空のまま。探索深さ、継続、命令、MGU は参照しない。

* `machine_uniform` は機械の各回答の主代入に対する通常の証明の存在を保証する。
* `correspondence` は、証人型列 V、代入 s、型環境 H、最終注釈 S を固定して、
  適格な証明かつ S がパターンであることと、操作的成功かつ s が S を解くことの同値を述べる。
  適格性は等式・節頭照合ごとに左から先行制約の確定値を伝播し、証人の型列が V の接頭辞で、
  元の制約と伝播後の制約が型環境の拡張に対して整合し、伝播後の制約が Miller パターンとなることを要求する。
* `computed_answer` はこの条件の下で、十分大きなすべての深さで両エンジンが返す
  同じ主解を通して、問い合わせ変数上の s が βη を法として因数分解できることを保証する。

一般の高階直観主義シーケント計算の uniformization や、全 HOHH に対する無条件の完全性は扱わない。
既存の構文・束縛環境・raising・原子呼出しの分類を共有する。例えば
`F a = b` には定数関数の証人があるが、空の先行制約ではパターン条件を満たさない。

## 高階直観主義論理の uniformization

[Proof/Uniformization.thy](Proof/Uniformization.thy) は Miller, Nadathur,
Pfenning & Scedrov, [Uniform proofs as a foundation for logic programming](https://doi.org/10.1016/0168-0072(91)90068-W)
(1991), §§5–6, Theorem 5 に沿って、次の同値を証明する。

```
finite P ⟹ (⋀a. a ∈ P ⟹ ∃d. D4 d ∧ d [] = a) ⟹ G4 g ⟹
  LJ P (g []) = U P (g [])
```

* `LJ` は集合文脈・単一後件・原子的初期式を持つカットなしの直観主義シーケント計算。
  選言左・存在左・偽左も使え、全称左・存在右で任意の型付き項を許す。
  `U` は非原子的な後件に右規則を要求し、証人を正の項に限定する。
* 式と項は既存の de Bruijn 項の βη 商。量化子の本体に項を適用して具体化する。
  固有変数規則は十分大きいすべての添字で前提を要求する cofinite 形式。
  `signatureHH` は型環境と量化子の型番号表をパラメータとする。
* `G4` と `D4` は代入引数列を受け取るテンプレートの相互帰納的文法。
  正性を `pos` と代入の可換性、剛性を全具体化での原子性で表す。
  `grammar` が対になった代入の補題を与える。`pos_type` は偽と含意を真と定数関数へ
  置き換える操作の型保存、`permute` は原子に対する文脈変換の一般化、
  `transform` は証人の正化と左規則の移動を同時に証明する。
* カット除去、原論文の β のみの構文からこの表現への翻訳、上の実行コアの
  `uniform` と本理論の `U` の相互翻訳は、この定理に含まれない。
  この同値には Miller パターン制限も探索深さ制限もない。

`isabelle build -d . LP_HOHH` の後に
`isabelle build_log -v LP_HOHH | grep 'no oracle dependencies'` で両理論の監査結果を確認できる。

## シーケント計算と抽象機械を結ぶ翻訳

[Proof/BridgeHH.thy](Proof/BridgeHH.thy) はコアの判断を HOHH 内の
**基礎 Horn 節**で表す。対象言語の結合子を同名の結合子へ写す翻訳とは異なる。
`native_separation` はこの区別が必要な例を示す。空の文脈で ∃P:o. P は
`U` で証明可能だが、空のプログラムで `ExG propT (Dyn (Slot 0))` を
`uniform` で導くことはできない。動的呼出しには照合する節が必要になる。

* `J` は局所節、束縛環境、ゴール、証人型列と制約の入出力を持つ。
  `codeJ` はこの判断を単射で原子に写す。各 `edge R [j1,...,jn] j` に
  `(codeJ j1 ∧ ... ∧ codeJ jn ∧ ⊤) ⊃ codeJ j` を割り当てる。
  `edge` は一段の構文規則と等式検査 R だけで定まり、証明や実行結果を参照しない。
  `typed_rules` は型番号 0 が命題型で、連言に通常の型を与えたときの型付けを示す。
* `compileJ` は各導出から有限個の節による証明の存在を導き、`reflectJ` は
  コアの導出可能性をモデルとして逆方向を証明する。`fixed_uniform` は
  全規則インスタンスを使う同値、`U_uniform` は有限部分集合を使う同値。
  `translateJ` で有限部分集合に G4/D4 の uniformization を適用する。
* `sourceJ` は型付け、証人、最終パターン条件と、`guarded` を使った有限部分集合の
  LJ 証明可能性を要求する。`LJ_machine_iff` は同じ証人型列と最終制約について
  そのような証人の存在と、ある深さでの機械の解の存在を同値にする。
  `machine_to_LJ` は機械の各主解から通常・制限付き両方の証明を得る。
  `LJ_to_machine` は十分大きい全深さでの主解と元の代入の βη 因数分解を保証する。

これは証人と制約に相対的な証明可能性の対応である。全規則集合は一般に無限で、
有限部分集合の存在証明は有限プログラムを出力するコンパイラではない。
任意の HOHH プログラムを元の構文のまま実行できるという完全性は含まない。

### 命題的 hereditary Harrop 断片の直接対応

[DirectHH.thy](Proof/DirectHH.thy) は Uniformization を直接 import する。
対象は次の相互再帰文法で、プログラムは D の有限リストとする。

```
G ::= ⊤ | p | G ∧ G | G ∨ G | D ⊃ G
D ::= G ⊃ p
```

p は固定された零項述語。事実は ⊤ ⊃ p と書く。再帰、同じ頭部を持つ複数の節、
局所節の入れ子を許す。量化子、等式、動的呼出しは対象外で、最大性は主張しない。

* 節 (p,b) の論理式は formP b ⊃ eig 0 p、コア構文は
  `Rule p [] (Global p) (coreP b)`。含意ゴールはその節を Local で追加する。
  各入力節から出力する節は一つで、導出判断を原子に変換する必要はない。
* `direct_hohh4` は型番号 0 を命題型とし、連言と選言に通常の型を与えると、
  翻訳結果が既存の型付き hohh4 に属することを示す。`direct_LJ` と
  `direct_uniform` は LJ、U、コアの uniform 証明の存在を結ぶ。
  `goodP` は含意左規則によって文脈に加わった原子の導出可能性を記録する。
* コアでは全述語に命題型を与え、問い合わせ変数列は空。
  照合で蓄積する等式の両辺は同じ剛体定数で、`patternP` が Miller 条件を保証する。
  `direct_sound` は executeWam の各解から LJ 証明を導く。`direct_complete` は
  LJ 証明から十分大きい全深さで executeWam と executeNaive に共通する解を得る。
  `direct_machine_iff` は LJ 証明可能性とある深さでの executeWam の成功の同値。
  再帰プログラムの失敗判定の停止性は含まない。
* `scoped_example` は呼出し元で r を仮定し、呼出し先で r ⊃ q を仮定して
  q を証明する例について、機械が成功する深さの存在を示す。
