# HOHH の証明を読む

論理側から読む場合は Uniformization、機械側から読む場合は HOHH から始める。
下図の矢印は import される理論から利用する理論へ向かう。標準ライブラリは省略した。

```mermaid
flowchart TD
  Static[Backend/Static] --> Uniformization
  Uniformization --> FocusHH
  HOHH --> MillerHH
  FocusHH --> StructuralHH
  MillerHH --> StructuralHH
  Uniformization --> PropHH
  Unified[Logic/Unified] --> HOHH
  PropHH --> DirectHH
  HOHH --> DirectHH
  Uniformization --> BridgeHH
  HOHH --> BridgeHH
  Uniformization --> QuantifiedHH
  QuantifiedHH --> PatternHH
  HOHH --> PatternHH
  PatternHH --> QuantifiedMachine
  QuantifiedMachine --> QuantifiedExamples
```

| 確認したいこと | 理論 | 主定理 |
|---|---|---|
| 高階直観主義論理から一様証明への変換 | [Uniformization](Uniformization.thy) | `hohh_uniformization` |
| 証人と制約があるコアでの解の計算 | [HOHH](HOHH.thy) | `correspondence`, `computed_answer` |
| 命題的断片の文法と導出 | [PropHH](PropHH.thy) | `direct_hohh4`, `direct_LJ`, `direct_derives` |
| 元の結合子を保ったコアへの翻訳 | [DirectHH](DirectHH.thy) | `direct_uniform`, `direct_machine_iff` |
| 一階量化と単項 Miller パターン | [QuantifiedHH](QuantifiedHH.thy), [PatternHH](PatternHH.thy) | `lj_paths`, `u_paths`, `advanceQ` |
| 量化断片の直接対応と共有変数の例 | [QuantifiedMachine](QuantifiedMachine.thy), [QuantifiedExamples](QuantifiedExamples.thy) | `quantified_uniform`, `quantified_machine_iff`, `shared_execution` |
| 節の具体化と構造的な対応条件 | [FocusHH](FocusHH.thy), [MillerHH](MillerHH.thy), [StructuralHH](StructuralHH.thy) | `focused_U`, `safe_machine`, `structural_machine` |
| コアの判断を原子として符号化する方法とその限界 | [BridgeHH](BridgeHH.thy) | `LJ_machine_iff`, `native_separation` |

以下のコマンドはリポジトリのルートで実行する。

```sh
isabelle build -d . LP_HOHH
isabelle build_log -v LP_HOHH | grep 'no oracle dependencies'
```

## HOHH コアとの対応（LP_HOHH）

`isabelle build -d . LP_HOHH` で [HOHH.thy](HOHH.thy) を検証する。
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

この理論単独では全 HOHH に対する無条件の完全性は扱わない。
既存の構文・束縛環境・raising・原子呼出しの分類を共有する。例えば
`F a = b` には定数関数の証人があるが、空の先行制約ではパターン条件を満たさない。

## 高階直観主義論理の uniformization

[Uniformization.thy](Uniformization.thy) は Miller, Nadathur,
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

## 命題的 hereditary Harrop 断片の直接対応

[PropHH.thy](PropHH.thy) で構文と論理側の導出を定義し、
[DirectHH.thy](DirectHH.thy) でコアの証明と抽象機械に結び付ける。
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

## 量化を含む直接対応

[QuantifiedHH.thy](QuantifiedHH.thy) の `matrixQ` を使い、次の二つの閉じたゴールを扱う。
個体型を ι、述語 p の型を ι → o とする。u と v は任意の単項構成子列で、
空列は恒等関数、列 [f,g] は引数 z に対して f(g(z)) を表す。

```
FirstQ   ∀x:ι. ∃y:ι. G(x,y)
HigherQ  ∃F:ι→ι. ∀x:ι. G(x,F x)

G ::= ⊤ | p(u(y)) | G ∧ G | G ∨ G | D ⊃ G
D ::= G ⊃ p(v(x))
```

節の本体にも同じ文法を使う。局所プログラムは再帰と同一述語の複数の節を許す。
事実は本体を ⊤ にした節である。プログラムはゴール内で導入し、初期文脈は空とする。
一階版の y は x のスコープで確保するため raising によって F x になる。
高階版の F は x の外で確保し、構文上で x に適用する。いずれも全出現で同一の変数を共有する。

### 証明の経路

1. `lj_paths` と `u_paths` はそれぞれ LJ と U の証明可能性を
   `∃w. holdsQ {} g w` と同値にする。`holdsQ` は構成子列 w を固定した帰納的導出である。
   呼出し p(u(y)) に対して頭部 p(v(x)) を選ぶとき、v = u @ w が必要になる。
   `cancelQ` は任意の βη 同値類から共通の w を取り出す。逆方向は λx.w(x) を用いる。
2. [PatternHH.thy](PatternHH.thy) では同じ構文木を `AllG`、`ExG`、`Local`、
   `Call` などへ翻訳する。`advanceQ` は照合ごとに型付け、充足性、Miller 条件を保存する。
   値の伝播が起きる場合は、伝播後の左辺が剛体の右辺と βη 同値であることを使う。
3. [QuantifiedMachine.thy](QuantifiedMachine.thy) の `quantified_uniform` は U と
   通常の uniform 証明の存在を同値にする。`quantified_sound` は executeWam の各解に適用できる。
   `quantified_complete` は十分大きい全深さで両エンジンに共通の解を保証する。
   `quantified_machine_iff` は LJ 証明可能性とある深さでの機械の成功の同値。
4. [QuantifiedExamples.thy](QuantifiedExamples.thy) で具体的な署名を与える。
   `quantified_hohh4` は型付き HOHH への所属を示す。`shared_execution` は
   q(v(x)) を事実として、q(y) ⊃ p(u(x)) を局所節として追加し、
   p(y) ∧ q(y) を問う。両方の量化順序で、成功の必要十分条件は u = v になる。
   [CLI 回帰テスト](../verification/quantified.queries) では各量化順序で一致と不一致を一例ずつ試す。

この範囲では利用者が導出ごとのパターン条件を仮定する必要はない。
任意の量化子交替、多引数の構成子・高階変数、複数の独立した存在変数、
節ごとの全称量化、動的述語呼出しはこの定理の対象外である。

## 量化と節選択の一般化

[FocusHH.thy](FocusHH.thy) の `focused_U` は任意の文脈で U と
ゴール簡約 `reduceF` の同値を示す。原子ゴールでは一つの節を選び、
`selectF` がその節の全称変数を具体化し、含意の前件を解く。
`opensF` は節の具体化と前件の列挙だけを行う。選択ごとに具体化は独立である。
`focused_LJ` は有限の G4/D4 問題について LJ との同値を与える。

[MillerHH.thy](MillerHH.thy) の `safe_machine` は
`safeM C P X g` のもとで通常の uniform 証明の存在と WAM の成功を同値にする。
`completeM` は両エンジンでの最終的な成功と可視変数に関する因数分解を与える。
`safeG` と `safeD` は構文を再帰的に調べる。局所節は将来導入される
固有変数の下でも使用でき、節の変数は使用時の環境に対して raising する。
`stableM` は各項について、型に合う閉じた剛体正規形による部分的な置換と
将来の証人型列の拡張のすべてに対しパターン検査を要求する。
この十分条件は証明探索や制約プールを参照しない。有限の構文検査による
判定手続きや、通常の Miller 条件からこの十分条件への含意は示していない。

[StructuralHH.thy](StructuralHH.thy) の `structural` ロケールは、
ソース式と機械側のゴール、文脈、環境、証人型列、将来取り得る代入の集合を
対応付ける関係 A を引数に取る。`layer` は一段の構造的な対応を指定する。

* 連言の右側では左側が導入した証人とそこで確定した選択を引き継ぐ。
* 全称ゴールでは十分新しいすべての固有記号について対応を求める。
  存在ゴールでは正の証人と機械側の割当てを両方向に対応付ける。
* 原子では `opensF` の各具体化と、`alloc` で新たに変数を確保した節との照合を
  両方向に対応付ける。前件は高々一つで、事実の本体は真とする。連言は一つの前件内で扱える。

`structural_uniform` は初期状態の対応 `linked` から U と uniform の同値を、
`structural_machine` はさらに有限の G4/D4 問題と `safeM` から LJ と WAM の同値を導く。
`aligned_uniform` と `aligned_machine` は具体的な代入集合 `extensionsS` から始める。
`openS` はどの型列拡張にも証人があり、既に確保した変数上で一致する
型付き代入への変更を許す条件である。`initialS`、`inhabitS`、`narrowS`
が初期状態、証人の取り出し、型列の中間点への制限を扱う。

いずれも条件付きである。一般の Miller 構文に対する A の構成、各段階での `openS`、
`layer` の成立、`safeM` の導出は未証明である。
[実行テスト](../verification/miller.queries) では ∃f ∀x ∃g ∀y ∀z の下で
二引数の f と g を使い、[全称節](../verification/miller.lp) を呼ぶ。
f x y が z に依存できない例と、g y z が raising により x に依存できる例を含む。

## 基礎 Horn 節による判断の符号化

[BridgeHH.thy](BridgeHH.thy) はコアの判断を HOHH 内の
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
