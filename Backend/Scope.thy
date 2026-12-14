theory Scope imports Store begin
datatype bindingD = Eigen nat | Logic nat nat
type_synonym frameEnv = "bindingD list"
fun raiseOver :: "nat \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr" where
 "raiseOver n 0 t=t"
| "raiseOver n (Suc k) t=Apply (raiseOver n k t) (Bound (n-Suc k))"
fun refTerm where
 "refTerm n (Eigen k)=Bound (n-Suc k)"
| "refTerm n (Logic x k)=raiseOver n k (Global (meta x))"
fun readSlot where
 "readSlot n e i=(case lookup e i of None \<Rightarrow> Slot 0 | Some r \<Rightarrow> refTerm n r)"
fun render :: "nat \<Rightarrow> frameEnv \<Rightarrow> expr \<Rightarrow> expr" where
 "render n e (Global p)=Global (2*p)"
| "render n e (Bound i)=Bound i"
| "render n e (Slot i)=readSlot n e i"
| "render n e (Apply f a)=Apply (render n e f) (render n e a)"
| "render n e (Bind A b)=Bind A (render (Suc n) e b)"
definition extend where "extend Z L X=Z @ map (\<lambda>A. telescope L A) X"
definition alloc :: "types \<Rightarrow> types \<Rightarrow> types \<Rightarrow> frameEnv \<Rightarrow> frameEnv" where "alloc Z L X e=map (\<lambda>i. Logic i (length L)) [length Z..<length Z+length X] @ e"
definition makeEq :: "types \<Rightarrow> ty \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> equation" where
 "makeEq L T a b=(L,T,a,b)"
lemma lift_scope:
 "typesOf G [] (B@L) t (telescope L A) \<Longrightarrow>
  typesOf G [] (B@L) (raiseOver (length (B@L)) (length L) t) A"
proof (induction L arbitrary:A B)
 case Nil then show ?case by simp
next
 case (Cons U L)
 have h:"typesOf G [] ((B@[U])@L) t (telescope L (Arr U A))" using Cons.prems by simp
 have b:"typesOf G [] (B@U#L) (Bound (length B)) U"
   by (simp add:infer_iff[symmetric] lookup_iff nth_append)
 show ?case using Cons.IH[OF h] b by (simp,meson typesOf.app)
qed
lemma world_meta: "i<length Z \<Longrightarrow> world C Z (meta i)=Z!i"
 by (simp add:world_def pick_def entry_def)
lemma world_fixed: "world C Z (2*p)=rigidEnv C p"
 proof - have "meta (indexD (2*p)) \<noteq> 2*p" unfolding meta_def by presburger
 then show ?thesis by (simp add:world_def pick_def rigidEnv_def) qed
definition scoped where
 "scoped C Z L e E \<longleftrightarrow> (\<forall>Y B i. i<length E \<longrightarrow>
   typesOf (world C (Z@Y)) [] (B@L) (readSlot (length (B@L)) e i) (E!i))"
lemma scope_empty[simp]: "scoped C Z L [] []" by (simp add:scoped_def)
lemma scope_weak:
 "scoped C Z L e E \<Longrightarrow> scoped C (Z@Y) (B@L) e E"
 unfolding scoped_def by (metis append_assoc)
lemma scope_pi:
 assumes s:"scoped C Z L e E"
 shows "scoped C Z (A#L) (Eigen (length L)#e) (A#E)"
 unfolding scoped_def
proof (intro allI impI)
 fix Y B i assume h:"i<length (A#E)"
 show "typesOf (world C (Z@Y)) [] (B@A#L)
   (readSlot (length (B@A#L)) (Eigen (length L)#e) i) ((A#E)!i)"
 proof (cases i)
  case 0
  have r:"typesOf (world C (Z@Y)) [] (B@A#L) (Bound (length B)) ((B@A#L)!length B)"
    by (rule typesOf.bound) simp
  then show ?thesis by (simp add:0 nth_append)
 next
  case (Suc j)
  have t:"scoped C Z (A#L) e E" using scope_weak[OF s,of "[]" "[A]"] by simp
  have u:"typesOf (world C (Z@Y)) [] (B@A#L) (readSlot (length (B@A#L)) e j) (E!j)" using t[unfolded scoped_def,rule_format,where i=j and Y=Y and B=B] h Suc by simp
  show ?thesis using u by (simp add:Suc)
 qed
qed
lemma scope_alloc:
 assumes s:"scoped C Z L e E"
 shows "scoped C (extend Z L X) L (alloc Z L X e) (X@E)"
 unfolding scoped_def
proof (intro allI impI)
 fix Y B i assume h:"i<length (X@E)"
 let ?G="world C (extend Z L X@Y)"
 show "typesOf ?G [] (B@L) (readSlot (length (B@L)) (alloc Z L X e) i) ((X@E)!i)"
 proof (cases "i<length X")
  case True
  have a:"?G (meta (length Z+i))=telescope L (X!i)"
    using True by (simp add:world_meta extend_def nth_append)
  have b:"typesOf ?G [] (B@L) (Global (meta (length Z+i))) (telescope L (X!i))"
    by (simp add:infer_iff[symmetric] a)
  have k:"lookup (alloc Z L X e) i=Some (Logic (length Z+i) (length L))"
   using True by (simp add:lookup_iff alloc_def nth_append)
  show ?thesis using lift_scope[OF b] True by (simp add:readSlot.simps k nth_append)
 next
  case False
  have n:"i-length X<length E" using False h by simp
  have k:"lookup (alloc Z L X e) i=lookup e (i-length X)"
    proof -
     have "\<And>x. lookup (alloc Z L X e) i=Some x \<longleftrightarrow> lookup e (i-length X)=Some x" using False by (simp add:lookup_iff alloc_def nth_append; arith)
     then show ?thesis by (metis option.exhaust)
    qed
  have t:"scoped C (extend Z L X) L e E" unfolding extend_def using scope_weak[OF s,where B="[]"] by simp
  have m:"typesOf ?G [] (B@L) (readSlot (length (B@L)) e (i-length X)) (E!(i-length X))"
    using t n unfolding scoped_def by blast
  show ?thesis using m by (simp add:k nth_append False)
 qed
qed
lemma render_type:
 assumes s:"scoped C Z L e E"
 shows "typesOf (rigidEnv C) E B a T \<Longrightarrow> typesOf (world C (Z@Y)) [] (B@L) (render (length (B@L)) e a) T"
proof (induction rule:typesOf.induct)
 case (symbol B c) show ?case by (simp add:infer_iff[symmetric] world_fixed)
next
 case (bound i B) then show ?case by (simp add:infer_iff[symmetric] lookup_iff nth_append)
next
 case (slot i B) show ?case using s[unfolded scoped_def,rule_format,where i=i and Y=Y and B=B] slot by simp
qed (auto intro:typesOf.intros)
end
