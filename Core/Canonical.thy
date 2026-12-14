theory Canonical imports Spines Reify begin

text \<open>The public syntax has literal argument lists. No permutations,
  unification steps, masks or executable search occur in its specification.
  Indices are relative to the current node. A parameter is a new unknown
  in the target context, with arguments in compressed order.\<close>
datatype canon = ConstC nat | BoundC nat | ApplyC canon canon | LambdaC canon
               | Flex nat "nat list"
type_synonym equations = "(canon \<times> canon) list"
fun view :: "valn \<Rightarrow> canon \<Rightarrow> obj" where
 "view v (ConstC c) = Co c"
| "view v (BoundC i) = Ix i"
| "view v (ApplyC a b) = Ap (view v a) (view v b)"
| "view v (LambdaC a) = Lam (view v a)"
| "view v (Flex x js) = ren (\<lambda>i. js!i) (v x)"

fun pattern :: "(nat \<Rightarrow> nat) \<Rightarrow> canon \<Rightarrow> bool" where
 "pattern ar (Flex x js) = (distinct js \<and> length js=ar x)"
| "pattern ar (LambdaC t) = pattern ar t"
| "pattern ar (ApplyC a b) = (pattern ar a \<and> pattern ar b)"
| "pattern ar _ = True"
definition patterns :: "(nat \<Rightarrow> nat) \<Rightarrow> equations \<Rightarrow> bool" where
 "patterns ar es \<longleftrightarrow> (\<forall>(a,b)\<in>set es. pattern ar a \<and> pattern ar b)"

definition solves :: "(nat \<Rightarrow> nat) \<Rightarrow> equations \<Rightarrow> valn \<Rightarrow> bool" where
 "solves ar es v \<longleftrightarrow> (\<forall>x. within (\<lambda>i. i<ar x) (v x)) \<and>
                       (\<forall>(a,b)\<in>set es. view v a=view v b)"

fun graft :: "valn \<Rightarrow> obj \<Rightarrow> obj" where
 "graft d (Co c) = Co c"
| "graft d (Ix i) = Ix i"
| "graft d (Ap a b) = Ap (graft d a) (graft d b)"
| "graft d (Lam a) = Lam (graft d a)"
| "graft d (Par x js) = ren (\<lambda>i. js!i) (d x)"

fun params :: "obj \<Rightarrow> obj set" where
 "params (Par x js) = {Par x js}"
| "params (Ap a b) = params a \<union> params b"
| "params (Lam a) = params a"
| "params _ = {}"
definition more_general :: "valn \<Rightarrow> valn \<Rightarrow> bool" where
 "more_general u v \<longleftrightarrow> (\<exists>d. (\<forall>x. v x=graft d (u x)) \<and>
     (\<forall>x js. Par x js \<in> (\<Union>i. params (u i)) \<longrightarrow> within (\<lambda>i. i<length js) (d x)))"

definition is_mgu :: "(nat \<Rightarrow> nat) \<Rightarrow> equations \<Rightarrow> valn \<Rightarrow> bool" where
 "is_mgu ar es u \<longleftrightarrow> solves ar es u \<and> (\<forall>v. solves ar es v \<longrightarrow> more_general u v)"

fun intern :: "canon \<Rightarrow> pat" where
 "intern (ConstC c) = Con c"
| "intern (BoundC i) = Ind i"
| "intern (LambdaC a) = Abs (intern a)"
| "intern (ApplyC a b) = App (intern a) (intern b)"
| "intern (Flex x js) = Hole x (extendP js)"
definition internal :: "equations \<Rightarrow> problem" where
 "internal es = map (\<lambda>(a,b). (intern a,intern b)) es"
lemma intern_ok:
 assumes a: "admiss (scopeM ar) v" and p: "pattern ar t"
 shows "denote v (intern t) = view v t"
 using p
proof (induction t)
 case (Flex x js)
 have h: "within (\<lambda>i. i<ar x) (v x)" using a by (simp add: scopeM_def admiss_def)
 show ?case
   apply (simp only: intern.simps denote.simps view.simps ren_equal)
   apply (rule within_mono[OF h])
   using Flex by (auto intro: spine_correct)
qed auto
lemma solutions_iff:
 assumes "patterns ar es"
 shows "solves ar es v \<longleftrightarrow> solution ar (internal es) v"
proof (cases "admiss (scopeM ar) v")
 case False then show ?thesis by (auto simp: solution_def solves_def admiss_def scopeM_def)
next
 case True
 have h: "(\<forall>x. within (\<lambda>i. i<ar x) (v x))" using True by (simp add: scopeM_def admiss_def)
 show ?thesis unfolding solves_def solution_def satisfies_def internal_def
   using assms unfolding patterns_def
   by (auto simp: True h split: prod.splits, metis intern_ok[OF True])+
qed

fun rankC :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
 "rankC [] j = 0"
| "rankC (i#xs) j = (if i=j then 0 else Suc (rankC xs j))"
lemma rank_ok: "j\<in>set xs \<Longrightarrow> rankC xs j < length xs \<and> xs!(rankC xs j)=j"
 by (induction xs) auto
definition compress :: "(nat \<Rightarrow> nat) \<Rightarrow> mask \<Rightarrow> valn \<Rightarrow> valn" where
 "compress ar M v = (\<lambda>x. ren (rankC (coords ar M x)) (v x))"

lemma compress_ok:
 assumes h: "admiss M v" "admiss (scopeM ar) v"
 shows "within (\<lambda>j. j<length (coords ar M x)) (compress ar M v x)"
proof -
 have w: "within (\<lambda>i. i\<in>set (coords ar M x)) (v x)"
   using h unfolding admiss_def scopeM_def coords_def by (simp add: within_and)
 show ?thesis unfolding compress_def within_ren
   by (rule within_mono[OF w]) (simp add: rank_ok)
qed

lemma graft_denote:
 assumes h: "admiss M v" "admiss (scopeM ar) v"
 shows "graft (compress ar M v) (denote (genericV ar M) t) = denote v t"
proof (induction t)
 case (Hole x p)
 have w: "within (\<lambda>i. i\<in>set (coords ar M x)) (v x)"
   using h unfolding admiss_def scopeM_def coords_def by (simp add: within_and)
 show ?case
   apply (simp only: genericV_def compress_def denote.simps ren.simps graft.simps ren_comp ren_equal)
   apply (rule within_mono[OF w])
   by (simp add: rank_ok)
qed auto

lemma params_arity:
 "Par x js \<in> params (denote (genericV ar M) t) \<Longrightarrow> length js=length (coords ar M x)"
 by (induction t) (auto simp: genericV_def)

theorem canonical_mgu:
 assumes ok: "miller ar (internal es) = Yes s M" and p: "patterns ar es"
 shows "is_mgu ar es (mgu ar s M)"
 unfolding is_mgu_def
proof (intro conjI allI impI)
 show "solves ar es (mgu ar s M)" using mgu_solves[OF ok] solutions_iff[OF p] by blast
next
 fix v assume v: "solves ar es v"
 have s: "solution ar (internal es) v" using v solutions_iff[OF p] by blast
 have f: "admiss M v \<and> v=applyS s v" by (rule factors[OF ok s])
 have a: "admiss M v" "admiss (scopeM ar) v" using f s by (auto simp: solution_def)
 show "more_general (mgu ar s M) v"
   unfolding more_general_def
 proof (intro exI[of _ "compress ar M v"] conjI allI impI)
   fix x
   show "v x = graft (compress ar M v) (mgu ar s M x)"
     unfolding mgu_def applyS_def by (subst graft_denote[OF a], metis applyS_def f)
 next
   fix x js
   assume "Par x js \<in> (\<Union>i. params (mgu ar s M i))"
   then have "length js = length (coords ar M x)"
     unfolding mgu_def applyS_def by (auto intro: params_arity)
   then show "within (\<lambda>i. i<length js) (compress ar M v x)"
     using compress_ok[OF a, of x] by simp
 qed
qed

definition unifyC :: "(nat \<Rightarrow> nat) \<Rightarrow> equations \<Rightarrow> valn option" where
 "unifyC ar es = (case miller ar (internal es) of No \<Rightarrow> None | Yes s M \<Rightarrow> Some (mgu ar s M))"

theorem sound_and_most_general:
 "patterns ar es \<Longrightarrow> unifyC ar es = Some u \<Longrightarrow> is_mgu ar es u"
 by (auto simp: unifyC_def split: answer.splits intro: canonical_mgu)

theorem completeC:
 assumes "patterns ar es"
 shows "unifyC ar es=None \<longleftrightarrow> \<not>(\<exists>v. solves ar es v)"
 using failure_iff[of ar "internal es"] solutions_iff[OF assms]
 by (cases "miller ar (internal es)") (auto simp: unifyC_def)
end
