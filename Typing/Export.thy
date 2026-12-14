theory Export imports Normalize begin
definition meta :: "nat \<Rightarrow> nat" where "meta x=2*x+1"
definition indexD :: "nat \<Rightarrow> nat" where "indexD i=(i-1) div 2"
lemma unmeta[simp]: "indexD (meta x)=x" by (simp add:indexD_def meta_def)
lemma meta_inj: "inj meta" by (metis injI unmeta)
definition pick where "pick C h i=(if meta (indexD i)=i then h (indexD i) else C i)"
lemma pick_fill: "pick C h=fill meta C h"
proof (rule ext)
 fix i
 show "pick C h i=fill meta C h i"
 proof (cases "i\<in>range meta")
  case True then obtain x where "i=meta x" by auto
  then show ?thesis by (simp add:pick_def meta_inj)
 next
  case False then have "meta (indexD i)\<noteq>i" by (metis range_eqI)
  then show ?thesis using False by (simp add:pick_def)
 qed
qed
fun pushD where
 "pushD (Flex x js) u a=Flex x (coordD (normalize u)#js)"
| "pushD f u a=ApplyC f a"
fun scan where
 "scan n (Var i)=(if i<n then BoundC i else pick ConstC (\<lambda>x. Flex x []) (i-n))"
| "scan n (D t)=LambdaC (scan (Suc n) t)"
| "scan n (f \<degree> a)=pushD (scan n f) a (scan n a)"
lemma scan_correct:
 "G \<turnstile> t : T \<Longrightarrow> scan n t=decode meta n t"
proof (induction arbitrary:n rule:typing.induct)
 case (App G s A B t)
 show ?case using normalize_correct[OF App.hyps(2)] by (cases "decode meta n s") (simp_all add:App.IH)
qed (auto simp:pick_fill fill_def)
definition front where
 "front C E R L T t=scan (length L) (longForm (ctx L (pick C (\<lambda>x. telescope (E x) (Atom (R x))))) T t)"
lemma front_correct:
 assumes r:"represents meta C E R L T t a"
 shows "front C E R L T t=a"
proof -
 have h:"ctx L (sig meta C E R) \<turnstile> t : T" using r unfolding represents_def by blast
 have u:"ctx L (sig meta C E R) \<turnstile> canonNF (ctx L (sig meta C E R)) T t : T"
  by (rule long_type(1)[OF conjunct1[OF canonNF_ok[OF h]]])
 show ?thesis unfolding front_def pick_fill sig_def[symmetric] longForm_correct[OF h] scan_correct[OF u]
  using decode_correct[OF meta_inj r] unfolding fromD_def .
qed
definition lower :: "env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> source \<Rightarrow> batch" where
 "lower C E R S=map (\<lambda>(L,T,t,u). (L,T,front C E R L T t,front C E R L T u)) S"
lemma lower_correct: "presentation meta C E R S Q \<Longrightarrow> lower C E R S=Q"
 unfolding presentation_def lower_def apply (elim conjE)
 apply (erule list_all2_induct)
  apply simp
 by (auto split:prod.splits intro:front_correct)
definition answerD where
 "answerD E K u=pick Var (\<lambda>x. closeD (length (E x)) (plugD E u (openSub meta K Var) x))"
lemma answerD_ok: "answerD E K u=theta meta E K u"
 by (simp only:answerD_def theta_def closeSub_def pick_fill)
definition runTyped where
 "runTyped C E R S=
  (case miller (arity E) (internal (erase (lower C E R S))) of
   No \<Rightarrow> None | Yes s M \<Rightarrow> Some (residual E M,answerD E (residual E M) (mgu (arity E) s M)))"
theorem executable_refinement:
 "Miller meta C E R S \<Longrightarrow> runTyped C E R S=typedUnify meta C E R S"
 by (simp only:runTyped_def typedUnify_def answerD_ok lower_correct[OF prepared])
theorem runTyped_principal:
 "Miller meta C E R S \<Longrightarrow> runTyped C E R S=Some (K,m) \<Longrightarrow> rawMGU meta C E R S K m"
 by (metis typed_sound_mgu executable_refinement)
theorem runTyped_complete:
 "Miller meta C E R S \<Longrightarrow> (runTyped C E R S=None \<longleftrightarrow> \<not>solvable meta C E R S)"
 by (metis typed_complete executable_refinement)

end
