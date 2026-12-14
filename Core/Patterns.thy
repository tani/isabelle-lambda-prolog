theory Patterns imports Main "HOL-Library.Code_Target_Nat" begin

text \<open>Canonical contextual syntax. A free unknown is saturated.
  Its occurrence is an injective spine, represented by a permutation
  restricted to the initial segment of its arity.\<close>
datatype permu = IdP | Sw nat nat | SeqP permu permu | Up permu
fun up :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
 "up f 0 = 0" | "up f (Suc i) = Suc (f i)"
fun runP :: "permu \<Rightarrow> nat \<Rightarrow> nat" where
 "runP IdP = id"
| "runP (Sw i j) = (\<lambda>k. if k=i then j else if k=j then i else k)"
| "runP (SeqP p q) = runP p \<circ> runP q"
| "runP (Up p) = up (runP p)"
fun flipP :: "permu \<Rightarrow> permu" where
 "flipP IdP = IdP"
| "flipP (Sw i j) = Sw i j"
| "flipP (SeqP p q) = SeqP (flipP q) (flipP p)"
| "flipP (Up p) = Up (flipP p)"
lemma flip_flip [simp]: "flipP (flipP p) = p" by (induction p) auto
lemma flip_left [simp]: "runP (flipP p) (runP p i) = i"
proof (induction p arbitrary: i)
  case (Up p) then show ?case by (cases i) auto
qed auto
lemma flip_right [simp]: "runP p (runP (flipP p) i) = i"
  using flip_left[of "flipP p" i] by simp
lemma inj_run: "inj (runP p)" by (metis injI flip_left)

datatype pat = Con nat | Ind nat | App pat pat | Abs pat | Hole nat permu
datatype obj = Co nat | Ix nat | Ap obj obj | Lam obj | Par nat "nat list"
type_synonym valn = "nat \<Rightarrow> obj"
type_synonym problem = "(pat \<times> pat) list"
type_synonym mask = "nat \<Rightarrow> nat \<Rightarrow> bool"

fun ren :: "(nat \<Rightarrow> nat) \<Rightarrow> obj \<Rightarrow> obj" where
 "ren f (Co c) = Co c"
| "ren f (Ix i) = Ix (f i)"
| "ren f (Ap a b) = Ap (ren f a) (ren f b)"
| "ren f (Lam t) = Lam (ren (up f) t)"
| "ren f (Par x is) = Par x (map f is)"

fun denote :: "valn \<Rightarrow> pat \<Rightarrow> obj" where
 "denote v (Con c) = Co c"
| "denote v (Ind i) = Ix i"
| "denote v (App a b) = Ap (denote v a) (denote v b)"
| "denote v (Abs t) = Lam (denote v t)"
| "denote v (Hole x p) = ren (runP p) (v x)"

fun allow :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> bool" where
 "allow P 0 = True" | "allow P (Suc i) = P i"
fun within :: "(nat \<Rightarrow> bool) \<Rightarrow> obj \<Rightarrow> bool" where
 "within P (Co c) = True"
| "within P (Ix i) = P i"
| "within P (Ap a b) = (within P a \<and> within P b)"
| "within P (Lam t) = within (allow P) t"
| "within P (Par x is) = (\<forall>i\<in>set is. P i)"

definition admiss :: "mask \<Rightarrow> valn \<Rightarrow> bool" where
 "admiss M w \<longleftrightarrow> (\<forall>i. within (M i) (w i))"
definition satisfies :: "valn \<Rightarrow> problem \<Rightarrow> bool" where
 "satisfies v es \<longleftrightarrow> (\<forall>(a,b)\<in>set es. denote v a = denote v b)"
definition scopeM :: "(nat \<Rightarrow> nat) \<Rightarrow> mask" where
 "scopeM ar = (\<lambda>x i. i < ar x)"
definition solution :: "(nat \<Rightarrow> nat) \<Rightarrow> problem \<Rightarrow> valn \<Rightarrow> bool" where
 "solution ar es v \<longleftrightarrow> admiss (scopeM ar) v \<and> satisfies v es"

text \<open>A contextual substitution has a target context of residual parameters.
  M x specifies the formal coordinates of residual x. An instance plugs
  arbitrary open trees at the residual parameters, including nonpatterns.\<close>
type_synonym binds = "(nat \<times> pat) list"
fun atS :: "binds \<Rightarrow> nat \<Rightarrow> pat" where
 "atS [] x = Hole x IdP"
| "atS ((i,t)#s) x = (if i=x then t else atS s x)"
definition applyS :: "binds \<Rightarrow> valn \<Rightarrow> valn" where
 "applyS s w = (\<lambda>x. denote w (atS s x))"
definition instanceOf :: "binds \<Rightarrow> mask \<Rightarrow> valn \<Rightarrow> bool" where
 "instanceOf s M v \<longleftrightarrow> (\<exists>w. admiss M w \<and> v = applyS s w)"
definition principal :: "(nat \<Rightarrow> nat) \<Rightarrow> problem \<Rightarrow> binds \<Rightarrow> mask \<Rightarrow> bool" where
 "principal ar es s M \<longleftrightarrow> (\<forall>v. solution ar es v \<longleftrightarrow> instanceOf s M v)"

lemma sat_nil [simp]: "satisfies v []" by (simp add: satisfies_def)
lemma sat_cons [simp]:
 "satisfies v ((a,b)#es) \<longleftrightarrow> denote v a=denote v b \<and> satisfies v es"
 by (simp add: satisfies_def)
lemma sat_append [simp]:
 "satisfies v (xs@ys) \<longleftrightarrow> satisfies v xs \<and> satisfies v ys"
 by (auto simp: satisfies_def)
lemma up_id [simp]: "up id = id" by (rule ext, rename_tac i, case_tac i) auto
lemma up_comp: "up (f \<circ> g) = up f \<circ> up g"
 by (rule ext, rename_tac i, case_tac i) auto
lemma ren_id [simp]: "ren id a = a"
 apply (induction a)
 apply (simp_all only: ren.simps up_id)
 by simp_all
lemma ren_comp: "ren f (ren g a) = ren (f \<circ> g) a"
 by (induction a arbitrary: f g) (auto simp: up_comp)
lemma ren_cancel [simp]: "ren (runP (flipP p)) (ren (runP p) t) = t"
 by (simp add: ren_comp comp_def id_def[symmetric])
lemma ren_cancel2 [simp]: "ren (runP p) (ren (runP (flipP p)) t) = t"
 using ren_cancel[of "flipP p" t] by simp
lemma allow_comp: "P \<circ> f = Q \<Longrightarrow> allow P \<circ> up f = allow Q"
 by (rule ext, rename_tac i, case_tac i) (auto simp: fun_eq_iff)
lemma within_ren: "within P (ren f t) \<longleftrightarrow> within (P \<circ> f) t"
 by (induction t arbitrary: f P) (auto simp: allow_comp[OF refl])
lemma allow_eq: "(\<lambda>i. up f i = up g i) = allow (\<lambda>i. f i = g i)"
 by (rule ext, rename_tac i, case_tac i) auto
lemma ren_equal: "ren f t = ren g t \<longleftrightarrow> within (\<lambda>i. f i=g i) t"
 by (induction t arbitrary: f g) (simp_all add: allow_eq map_eq_conv)
lemma allow_and: "allow (\<lambda>i. P i \<and> Q i) = (\<lambda>i. allow P i \<and> allow Q i)"
 by (rule ext, rename_tac i, case_tac i) auto
lemma within_and: "within (\<lambda>i. P i \<and> Q i) t \<longleftrightarrow> within P t \<and> within Q t"
 by (induction t arbitrary: P Q) (auto simp: allow_and)
lemma within_top [simp]: "within (\<lambda>_. True) t"
proof -
 have h: "allow (\<lambda>_. True) = (\<lambda>_. True)" by (rule ext, rename_tac i, case_tac i) auto
 show ?thesis by (induction t) (auto simp: h)
qed
fun moveP :: "permu \<Rightarrow> pat \<Rightarrow> pat" where
 "moveP r (Con c) = Con c"
| "moveP r (Ind i) = Ind (runP r i)"
| "moveP r (App a b) = App (moveP r a) (moveP r b)"
| "moveP r (Abs a) = Abs (moveP (Up r) a)"
| "moveP r (Hole x p) = Hole x (SeqP r p)"

fun replaceP :: "binds \<Rightarrow> pat \<Rightarrow> pat" where
 "replaceP s (Con c) = Con c"
| "replaceP s (Ind i) = Ind i"
| "replaceP s (App a b) = App (replaceP s a) (replaceP s b)"
| "replaceP s (Abs a) = Abs (replaceP s a)"
| "replaceP s (Hole x p) = moveP p (atS s x)"

definition rewriteE :: "nat \<Rightarrow> pat \<Rightarrow> problem \<Rightarrow> problem" where
 "rewriteE x t es = map (\<lambda>(a,b). (replaceP [(x,t)] a, replaceP [(x,t)] b)) es"

lemma den_move [simp]: "denote v (moveP p t) = ren (runP p) (denote v t)"
 by (induction t arbitrary: p) (auto simp: ren_comp)
lemma den_replace [simp]: "denote v (replaceP s t) = denote (applyS s v) t"
 by (induction t) (auto simp: applyS_def)
lemma singleS: "applyS [(x,t)] v = v(x:=denote v t)"
 by (rule ext) (simp add: applyS_def)
lemma sat_rewrite:
 "satisfies v (rewriteE x t es) \<longleftrightarrow> satisfies (v(x:=denote v t)) es"
 by (induction es) (auto simp: rewriteE_def singleS fun_upd_def split: prod.splits)

fun varsP :: "pat \<Rightarrow> nat set" where
 "varsP (Con c) = {}"
| "varsP (Ind i) = {}"
| "varsP (App a b) = varsP a \<union> varsP b"
| "varsP (Abs a) = varsP a"
| "varsP (Hole x p) = {x}"

lemma unused: "x \<notin> varsP t \<Longrightarrow> denote (v(x:=u)) t = denote v t"
 by (induction t) auto

fun weightO :: "obj \<Rightarrow> nat" where
 "weightO (Ap a b) = Suc (weightO a + weightO b)"
| "weightO (Lam a) = Suc (weightO a)"
| "weightO _ = 1"
lemma wt_ren [simp]: "weightO (ren r t) = weightO t"
 by (induction t arbitrary: r) auto
lemma occurrence: "x \<in> varsP t \<Longrightarrow> weightO (v x) \<le> weightO (denote v t)"
 by (induction t) auto
lemma proper_occurs:
 "x \<in> varsP t \<Longrightarrow> (\<And>p. t \<noteq> Hole x p) \<Longrightarrow> ren (runP r) (v x) \<noteq> denote v t"
proof -
 assume h: "x \<in> varsP t" and z: "\<And>p. t \<noteq> Hole x p"
 have "weightO (v x) < weightO (denote v t)" using h z by (cases t) (auto dest: occurrence[where v=v])
 then show ?thesis by (metis wt_ren less_irrefl)
qed
end
