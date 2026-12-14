theory Raw imports Principal begin

text \<open>Parallel substitution on global de Bruijn indices, leaving the first n
 indices local. Values of the substitution are terms in the target signature.\<close>
fun parS :: "nat \<Rightarrow> sub \<Rightarrow> dB \<Rightarrow> dB" where
 "parS n w (Var i)=(if i<n then Var i else rn ((+) n) (w (i-n)))"
| "parS n w (f \<degree> a)=parS n w f \<degree> parS n w a"
| "parS n w (D t)=D (parS (Suc n) w t)"
lemma shift_rn: "k\<le>n \<Longrightarrow> lift (rn ((+) n) t) k = rn ((+) (Suc n)) t"
proof -
 assume h:"k\<le>n"
 have "(\<lambda>i. if i<k then i else Suc i) \<circ> (+) n = (+) (Suc n)"
   by (rule ext, simp only:comp_apply, use h in \<open>auto\<close>)
 then show ?thesis by (simp only:rnl[symmetric] rn_comp)
qed
lemma par_lift: "k\<le>n \<Longrightarrow> parS (Suc n) w (lift t k) = lift (parS n w t) k"
 by (induction t arbitrary:k n) (auto simp:shift_rn split:if_splits)

lemma par_sub:
 "k\<le>n \<Longrightarrow> parS n w (t[u/k])=(parS (Suc n) w t)[parS n w u/k]"
proof (induction t arbitrary:n k u)
 case (Var i)
 show ?case
 proof (cases "i\<le>n")
  case True then show ?thesis using Var.prems by (auto simp:subst_Var)
 next
  case False
  then obtain j where j:"i=Suc j" "n\<le>j" by (cases i) auto
  show ?thesis using j Var.prems
   by (simp add:shift_rn[OF Var.prems,symmetric] subst_Var)
 qed
next
 case (Abs t)
 then show ?case by (simp add:par_lift)
qed simp
lemma par_beta: "beta t u \<Longrightarrow> beta (parS n w t) (parS n w u)"
 by (induction arbitrary:n rule:beta.induct) (auto simp:par_sub)
lemma par_eta: "eta t u \<Longrightarrow> eta (parS n w t) (parS n w u)"
proof (induction arbitrary:n rule:eta.induct)
 case (eta s dummy)
 have eq:"parS (Suc n) w s=lift (parS n w (s[dummy/0])) 0"
   by (simp only:par_lift[OF zero_le,symmetric] lift_subst_dummy[OF eta.hyps])
 show ?case using eta.eta[of "lift (parS n w (s[dummy/0])) 0" dummy] by (simp add:eq del:lift_subst)
qed auto
lemma par_cv: "t \<simeq> u \<Longrightarrow> parS n w t \<simeq> parS n w u"
 by (induction rule:rtranclp_induct) (auto intro:rtranclp.rtrancl_into_rtrancl par_beta par_eta)

fun telescope :: "ty list \<Rightarrow> ty \<Rightarrow> ty" where
 "telescope [] T=T" | "telescope (A#L) T=telescope L (Arr A T)"
fun closeD :: "nat \<Rightarrow> dB \<Rightarrow> dB" where
 "closeD 0 t=t" | "closeD (Suc k) t=closeD k (D t)"
fun spine :: "nat list \<Rightarrow> dB \<Rightarrow> dB" where
 "spine [] t=t" | "spine (i#js) t=spine js t \<degree> Var i"
lemma rn_var_sub:
 "(\<And>i. (Var (f i))[Var j/k]=Var (g i)) \<Longrightarrow> (rn f t)[Var j/k]=rn g t"
proof (induction t arbitrary:f g j k)
 case (Abs t)
 show ?case
   apply simp
   apply (rule Abs.IH)
   subgoal for i
   proof (cases i)
    case 0 then show ?thesis by simp
   next
    case (Suc l) then show ?thesis using Abs.prems[of l] by (auto simp:subst_Var split:if_splits)
   qed
   done
qed auto

lemma spine_beta:
 "spine js (rn ((+) n) (closeD (length js) t)) \<simeq> rn (wk n js) t"
proof (induction js arbitrary:t)
 case Nil
 have "wk n []=(+) n" by (rule ext) (simp add:wk_def)
 then show ?case by simp
next
 case (Cons i js)
 have a:"spine (i#js) (rn ((+) n) (closeD (length (i#js)) t)) \<simeq> D (rn (up (wk n js)) t) \<degree> Var i"
   using cv_APP[OF Cons.IH[of "D t"] rtranclp.rtrancl_refl,of "Var i"] by (simp only:spine.simps length_Cons closeD.simps rn.simps)
 have b:"(rn (up (wk n js)) t)[Var i/0]=rn (wk n (i#js)) t"
   by (rule rn_var_sub,rename_tac k,case_tac k) (auto simp:wk_def)
 show ?case by (rule cv_trans[OF a],rule cv_step,rule beta_in,subst b[symmetric],rule beta.beta)
qed
lemma ctx_nil[simp]: "ctx [] C=C" by (rule ext) (simp add:ctx_def)
lemma close_type:
 "ctx L C \<turnstile> t : T \<Longrightarrow> C \<turnstile> closeD (length L) t : telescope L T"
 by (induction L arbitrary:t T) (auto simp:ctx_cons)
lemma close_cv: "s \<simeq> t \<Longrightarrow> closeD n s \<simeq> closeD n t"
 by (induction n arbitrary:s t) (auto simp only:closeD.simps intro:cv_ABS)
fun expose :: "nat \<Rightarrow> dB \<Rightarrow> dB" where
 "expose 0 t=t" | "expose (Suc k) t=lift (expose k t) 0 \<degree> Var 0"
lemma expose_type: "C \<turnstile> t : telescope L T \<Longrightarrow> ctx L C \<turnstile> expose (length L) t : T"
proof (induction L arbitrary:T)
 case (Cons A L)
 have h:"ctx L C \<turnstile> expose (length L) t : Arr A T" using Cons.IH Cons.prems by simp
 show ?case by (simp only:ctx_cons length_Cons expose.simps,rule typing.App[where T=A],rule lift_type[OF h],auto)
qed simp
lemma close_expose: "t \<simeq> closeD n (expose n t)"
proof (induction n)
 case 0 then show ?case by simp
next
 case (Suc n)
 show ?case by (simp only:expose.simps closeD.simps,rule cv_trans[OF Suc.IH],rule close_cv,rule eta_expand)
qed
lemma par_cong:
 "(\<And>i. w i \<simeq> v i) \<Longrightarrow> parS n w t \<simeq> parS n v t"
 by (induction t arbitrary:n) (auto simp only:parS.simps split:if_splits intro:cv_APP cv_ABS rn_cv)

definition fill :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a" where
 "fill j C h i=(if i\<in>range j then h (inv j i) else C i)"
lemma fill_in[simp]: "inj j \<Longrightarrow> fill j C h (j i)=h i" by (simp add:fill_def)
lemma fill_out[simp]: "i\<notin>range j \<Longrightarrow> fill j C h i=C i" by (simp add:fill_def)
definition sig :: "(nat \<Rightarrow> nat) \<Rightarrow> env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> env" where
 "sig j C E R=fill j C (\<lambda>x. telescope (E x) (Atom (R x)))"
definition closeSub :: "(nat \<Rightarrow> nat) \<Rightarrow> tel \<Rightarrow> sub \<Rightarrow> sub" where
 "closeSub j E w=fill j Var (\<lambda>x. closeD (length (E x)) (w x))"
definition openSub :: "(nat \<Rightarrow> nat) \<Rightarrow> tel \<Rightarrow> sub \<Rightarrow> sub" where
 "openSub j E s x=expose (length (E x)) (s (j x))"
definition substitution where
 "substitution j E R H s \<longleftrightarrow> (\<forall>i. i\<notin>range j \<longrightarrow> s i=Var i) \<and>
     (\<forall>x. H \<turnstile> s (j x) : telescope (E x) (Atom (R x)))"
lemma closeSub_type:
 "inj j \<Longrightarrow> typedSub H E R w \<Longrightarrow> substitution j E R H (closeSub j E w)"
 unfolding substitution_def closeSub_def typedSub_def by (auto intro:close_type)
lemma openSub_type:
 "substitution j E R H s \<Longrightarrow> typedSub H E R (openSub j E s)"
 unfolding substitution_def openSub_def typedSub_def by (blast intro:expose_type)
lemma reopen:
 assumes h:"inj j" "substitution j E R H s"
 shows "s i \<simeq> closeSub j E (openSub j E s) i"
proof (cases "i\<in>range j")
 case True then obtain x where "i=j x" by auto
 have it:"i=j x" by fact
 show ?thesis unfolding closeSub_def openSub_def by (simp only:it fill_in[OF h(1)],rule close_expose)
next
 case False then show ?thesis using h unfolding substitution_def closeSub_def by simp
qed

fun codeD :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> canon \<Rightarrow> dB" where
 "codeD j n (ConstC c)=Var (n+c)"
| "codeD j n (BoundC i)=Var i"
| "codeD j n (ApplyC f a)=codeD j n f \<degree> codeD j n a"
| "codeD j n (LambdaC a)=D (codeD j (Suc n) a)"
| "codeD j n (Flex x js)=spine js (Var (n+j x))"
fun clean :: "(nat \<Rightarrow> nat) \<Rightarrow> canon \<Rightarrow> bool" where
 "clean j (ConstC c)=(c\<notin>range j)"
| "clean j (ApplyC f a)=(clean j f \<and> clean j a)"
| "clean j (LambdaC b)=clean j b"
| "clean j _=True"
lemma spine_type:
 "G \<turnstile> t : telescope (map G js) T \<Longrightarrow> G \<turnstile> spine js t : T"
 by (induction js arbitrary:T) (auto intro:typing.App)
lemma mapped:
 "args L js Ts \<Longrightarrow> map (ctx L C) js=Ts"
 by (auto simp:args_def intro:map_cong ctx_bound)
lemma par_spine:
 "\<forall>i\<in>set js. i<n \<Longrightarrow> parS n s (spine js t)=spine js (parS n s t)"
 by (induction js) auto
lemma code_type:
 assumes h:"inj j"
 shows "cp C E R L a T \<Longrightarrow> clean j a \<Longrightarrow> ctx L (sig j C E R) \<turnstile> codeD j (length L) a : T"
 "cr C E R L a T \<Longrightarrow> clean j a \<Longrightarrow> ctx L (sig j C E R) \<turnstile> codeD j (length L) a : T"
proof (induction rule:cp_cr.inducts)
 case (cFlex js L x)
 show ?case
   apply (simp only:codeD.simps,rule spine_type,rule typing.Var)
   using cFlex h by (simp add:sig_def mapped)
qed (auto simp:ctx_cons sig_def h ctx_bound)
lemma code_beta:
 assumes h:"inj j"
 shows "cp C E R L a T \<Longrightarrow> clean j a \<Longrightarrow> parS (length L) (closeSub j E w) (codeD j (length L) a) \<simeq> inst (length L) w a"
 "cr C E R L a T \<Longrightarrow> clean j a \<Longrightarrow> parS (length L) (closeSub j E w) (codeD j (length L) a) \<simeq> inst (length L) w a"
proof (induction rule:cp_cr.inducts)
 case (cFlex js L x)
 have a:"\<forall>i\<in>set js. i<length L" "length (E x)=length js" using cFlex unfolding args_def by (auto,metis length_map)
 have r:"parS (length L) (closeSub j E w) (Var (length L + j x)) = rn ((+) (length L)) (closeD (length js) (w x))" by (simp add:closeSub_def h a)
 show ?case unfolding codeD.simps inst.simps par_spine[OF a(1)] r by (rule spine_beta)
next
 case (cLam A L t B) show ?case unfolding codeD.simps parS.simps inst.simps by (rule cv_ABS,use cLam in \<open>simp only:clean.simps length_Cons\<close>)
next
 case (cApp L f A B a)
 show ?case unfolding codeD.simps parS.simps inst.simps by (rule cv_APP;use cApp in \<open>auto simp only:clean.simps\<close>)
qed (auto simp:closeSub_def)
lemma cp_env:
 "cp C E R L a T \<Longrightarrow> clean j a \<Longrightarrow> (\<And>i. i\<notin>range j \<Longrightarrow> H i=C i) \<Longrightarrow> cp H E R L a T"
 "cr C E R L a T \<Longrightarrow> clean j a \<Longrightarrow> (\<And>i. i\<notin>range j \<Longrightarrow> H i=C i) \<Longrightarrow> cr H E R L a T"
 by (induction rule:cp_cr.inducts) (auto intro:cp_cr.intros,metis cConst)
end
