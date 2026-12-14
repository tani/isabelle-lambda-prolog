theory Guard imports Static begin

fun checkLong :: "env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> types \<Rightarrow> canon \<Rightarrow> ty \<Rightarrow> bool"
 and checkNeu :: "env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> types \<Rightarrow> canon \<Rightarrow> ty option" where
 "checkLong C E R L (LambdaC b) (Arr A B)=checkLong C E R (A#L) b B"
| "checkLong C E R L (Flex x js) (Atom a)=(distinct js \<and> list_all (\<lambda>i. i<length L) js \<and> map ((!) L) js=E x \<and> a=R x)"
| "checkLong C E R L t (Atom a)=(checkNeu C E R L t=Some (Atom a))"
| "checkLong C E R L t (Arr A B)=False"
| "checkNeu C E R L (ConstC c)=Some (C c)"
| "checkNeu C E R L (BoundC i)=lookup L i"
| "checkNeu C E R L (ApplyC f a)=(case checkNeu C E R L f of
    Some (Arr A B) \<Rightarrow> if checkLong C E R L a A then Some B else None | _ \<Rightarrow> None)"
| "checkNeu C E R L _=None"
lemma kc: "C c=T \<Longrightarrow> cr C E R L (ConstC c) T" by (metis cConst)
lemma kb: "i<length L \<Longrightarrow> L!i=T \<Longrightarrow> cr C E R L (BoundC i) T" by (metis cBound)
lemma kf: "distinct js \<Longrightarrow> (\<forall>i\<in>set js. i<length L) \<Longrightarrow> map ((!) L) js=E x \<Longrightarrow> cp C E R L (Flex x js) (Atom (R x))" by (auto intro: cFlex simp:args_def)
lemma checked_canon:
 "(\<forall>T. checkLong C E R L t T \<longrightarrow> cp C E R L t T) \<and>
  (\<forall>U. checkNeu C E R L t=Some U \<longrightarrow> cr C E R L t U)"
proof (induction t arbitrary:L)
 case (ConstC c)
 show ?case
  apply (intro conjI allI impI)
  subgoal for T by (cases T) (auto simp:lookup_iff args_def list_all_iff intro:kf cLam cBase kc kb)
  by (auto simp:lookup_iff intro:kc kb)
next
 case (BoundC k)
 show ?case
  apply (intro conjI allI impI)
  subgoal for T by (cases T) (auto simp:lookup_iff args_def list_all_iff intro:kf cLam cBase kc kb)
  by (auto simp:lookup_iff intro:kc kb)
next
 case (ApplyC a b)
 have h:"\<And>U. checkNeu C E R L (ApplyC a b)=Some U \<Longrightarrow> cr C E R L (ApplyC a b) U"
  using ApplyC.IH(1)[of L] ApplyC.IH(2)[of L] by (auto split:option.splits LambdaType.type.splits if_splits,blast intro:cApp)
 show ?case
  apply (intro conjI allI impI)
  subgoal for T by (cases T) (simp_all only:checkLong.simps,blast intro:cBase h)
  by (rule h,assumption)
next
 case (LambdaC a)
 show ?case
  apply (intro conjI allI impI)
  subgoal for T using LambdaC.IH by (cases T) (auto simp:lookup_iff args_def list_all_iff intro:kf cLam cBase kc kb)
  by (auto simp:lookup_iff intro:kc kb)
next
 case (Flex x js)
 show ?case
  apply (intro conjI allI impI)
  subgoal for T by (cases T) (auto simp:lookup_iff args_def list_all_iff intro:kf cLam cBase kc kb)
  by (auto simp:lookup_iff intro:kc kb)
qed
lemma check_cp: "checkLong C E R L t T \<Longrightarrow> cp C E R L t T" using checked_canon by blast
lemma check_base:
 "checkNeu C E R L a=Some (Atom b) \<Longrightarrow> checkLong C E R L a (Atom b)"
 by (cases a) auto
lemma cp_check:
 "cp C E R L t T \<Longrightarrow> checkLong C E R L t T"
 "cr C E R L t T \<Longrightarrow> checkNeu C E R L t=Some T"
 by (induction rule:cp_cr.inducts) (auto simp:args_def list_all_iff lookup_iff intro:check_base)
fun freshC where
 "freshC (ConstC c)=(meta (indexD c)\<noteq>c)"
| "freshC (ApplyC f a)=(freshC f \<and> freshC a)"
| "freshC (LambdaC b)=freshC b"
| "freshC _=True"
lemma freshC_iff: "freshC t=clean meta t"
proof (induction t)
 case (ConstC c)
 then show ?case by (cases "c\<in>range meta") (auto,metis range_eqI)
qed auto

definition accepts where
 "accepts C E R L T t =
  (let a=front C E R L T t in
     checkLong C E R L a T \<and> freshC a \<and> normalize t=normalize (codeD meta (length L) a))"
lemma accepts_iff:
 assumes t:"ctx L (sig meta C E R) \<turnstile> t : T"
 shows "accepts C E R L T t \<longleftrightarrow> (\<exists>a. represents meta C E R L T t a)"
proof -
 have h:"\<And>a. cp C E R L a T \<Longrightarrow> clean meta a \<Longrightarrow> normalize (codeD meta (length L) a)=nf (codeD meta (length L) a)"
   by (intro normalize_correct[OF code_type(1)[OF meta_inj]]) assumption+
 show ?thesis
 proof
  assume "accepts C E R L T t"
  then show "\<exists>a. represents meta C E R L T t a"
    unfolding accepts_def Let_def freshC_iff represents_def normalize_correct[OF t] by (metis h t check_cp(1))
 next
  assume "\<exists>a. represents meta C E R L T t a"
  then obtain a where a:"represents meta C E R L T t a" by blast
  show "accepts C E R L T t" unfolding accepts_def Let_def freshC_iff front_correct[OF a] normalize_correct[OF t]
   using a unfolding represents_def by (metis cp_check(1) h)
 qed
qed
end
