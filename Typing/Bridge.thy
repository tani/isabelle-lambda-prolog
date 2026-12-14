theory Bridge imports Long Typed begin
type_synonym sub = "nat \<Rightarrow> dB"
definition ctx :: "ty list \<Rightarrow> env \<Rightarrow> env" where
 "ctx L C i = (if i<length L then L!i else C (i-length L))"
lemma ctx_cons: "ctx (A#L) C = (ctx L C)\<langle>0:A\<rangle>"
 by (rule ext,rename_tac i,case_tac i) (auto simp:ctx_def shift_def)
lemma ctx_bound: "i<length L \<Longrightarrow> ctx L C i=L!i" by (simp add:ctx_def)
lemma ctx_free[simp]: "ctx L C (length L+i)=C i" by (simp add:ctx_def)
definition args :: "ty list \<Rightarrow> nat list \<Rightarrow> ty list \<Rightarrow> bool" where
 "args L js Ts \<longleftrightarrow> (\<forall>i\<in>set js. i<length L) \<and> map ((!) L) js=Ts"
definition wk :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
 "wk n js i = (if i<length js then js!i else n+(i-length js))"
lemma wk_type:
 "args L js Ts \<Longrightarrow> ctx L C (wk (length L) js i)=ctx Ts C i"
proof -
 assume a: "args L js Ts"
 have h: "Ts=map ((!) L) js" "\<And>j. j<length js \<Longrightarrow> js!j<length L" using a unfolding args_def by (blast dest:nth_mem)+
 show ?thesis by (cases "i<length js") (simp_all add:wk_def ctx_def h)
qed
lemma wk_len: "args L js Ts \<Longrightarrow> length js=length Ts"
 unfolding args_def by auto
fun packD :: "nat \<Rightarrow> dB \<Rightarrow> obj" where
 "packD n (Var i) = (if i<n then Ix i else Co (i-n))"
| "packD n (a \<degree> b) = Ap (packD n a) (packD n b)"
| "packD n (D a) = Lam (packD (Suc n) a)"
fun readD :: "nat \<Rightarrow> sub \<Rightarrow> obj \<Rightarrow> dB" where
 "readD n w (Ix i) = Var i"
| "readD n w (Co c) = Var (n+c)"
| "readD n w (Ap a b) = readD n w a \<degree> readD n w b"
| "readD n w (Lam a) = D (readD (Suc n) w a)"
| "readD n w (Par x js) = rn (wk n js) (w x)"
lemma unpack[simp]: "readD n w (packD n t)=t"
 by (induction t arbitrary:n) auto
lemma pack_inj: "packD n t=packD n u \<Longrightarrow> t=u" by (metis unpack)
lemma pack_scope: "within (\<lambda>i. i<n) (packD n t)"
proof (induction t arbitrary:n)
 case (Abs t)
 have "allow (\<lambda>i. i<n) = (\<lambda>i. i<Suc n)" by (rule ext,rename_tac i,case_tac i) auto
 then show ?case by (simp add:Abs.IH)
qed auto

lemma pack_rn:
 "(\<And>i. i<k \<Longrightarrow> f i=g i) \<Longrightarrow> (\<And>i. i<k \<Longrightarrow> g i<n) \<Longrightarrow> (\<And>j. f (k+j)=n+j) \<Longrightarrow>
 packD n (rn f t)= ren g (packD k t)"
proof (induction t arbitrary:n k f g)
 case (Var i)
 show ?case
 proof (cases "i<k")
  case True then show ?thesis by (simp add:Var.prems)
 next
  case False then have "f i=n+(i-k)" using Var.prems(3)[of "i-k"] by simp
  then show ?thesis using False by simp
 qed
next
 case (Abs t)
 show ?case
   apply (simp only: rn.simps packD.simps ren.simps)
   apply (rule arg_cong[where f=Lam],rule Abs.IH)
   subgoal for i by (cases i) (simp_all add:Abs.prems)
   subgoal for i by (cases i) (simp_all add:Abs.prems)
   by (simp add:Abs.prems)
qed simp

lemma pack_wk:
 "\<forall>i\<in>set js. i<n \<Longrightarrow> length js=k \<Longrightarrow>
 packD n (rn (wk n js) t)=ren ((!) js) (packD k t)"
 by (rule pack_rn) (auto simp:wk_def nth_mem)

definition typedSub :: "env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> sub \<Rightarrow> bool" where
 "typedSub C E R w \<longleftrightarrow> (\<forall>x. ctx (E x) C \<turnstile> w x : Atom (R x))"
definition enc :: "tel \<Rightarrow> sub \<Rightarrow> valn" where "enc E w x=packD (length (E x)) (w x)"
definition normSub :: "env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> sub \<Rightarrow> sub" where
 "normSub C E R w x=canonNF (ctx (E x) C) (Atom (R x)) (w x)"
lemma enc_scope: "admiss (scopeM (arity E)) (enc E w)"
 by (simp add:admiss_def scopeM_def arity_def enc_def pack_scope)
lemma norm_valid:
 "typedSub C E R w \<Longrightarrow> lng (ctx (E x) C) (normSub C E R w x) (Atom (R x))"
 "typedSub C E R w \<Longrightarrow> w x \<simeq> normSub C E R w x"
 unfolding typedSub_def normSub_def by (blast dest:canonNF_ok)+

fun inst :: "nat \<Rightarrow> sub \<Rightarrow> canon \<Rightarrow> dB" where
 "inst n w (ConstC c) = Var (n+c)"
| "inst n w (BoundC i) = Var i"
| "inst n w (ApplyC f a)=inst n w f \<degree> inst n w a"
| "inst n w (LambdaC b)=D (inst (Suc n) w b)"
| "inst n w (Flex x js)=rn (wk n js) (w x)"
lemma inst_cv: "(\<And>x. w x \<simeq> v x) \<Longrightarrow> inst n w t \<simeq> inst n v t"
 by (induction t arbitrary:n) (auto simp only:inst.simps intro:cv_APP cv_ABS rn_cv)

inductive cp :: "env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> ty list \<Rightarrow> canon \<Rightarrow> ty \<Rightarrow> bool"
 and cr :: "env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> ty list \<Rightarrow> canon \<Rightarrow> ty \<Rightarrow> bool"
 for C E R where
 cLam: "cp C E R (A#L) t B \<Longrightarrow> cp C E R L (LambdaC t) (Arr A B)"
| cBase: "cr C E R L t (Atom a) \<Longrightarrow> cp C E R L t (Atom a)"
| cFlex: "distinct js \<Longrightarrow> args L js (E x) \<Longrightarrow> cp C E R L (Flex x js) (Atom (R x))"
| cConst: "cr C E R L (ConstC c) (C c)"
| cBound: "i<length L \<Longrightarrow> cr C E R L (BoundC i) (L!i)"
| cApp: "cr C E R L f (Arr A B) \<Longrightarrow> cp C E R L a A \<Longrightarrow> cr C E R L (ApplyC f a) B"

lemma cp_pattern:
 "cp C E R L t T \<Longrightarrow> pattern (arity E) t"
 "cr C E R L t T \<Longrightarrow> pattern (arity E) t \<and> headP (intern t)"
 by (induction rule:cp_cr.inducts) (auto simp:arity_def dest:wk_len)
lemma cp_eval:
 "cp C E R L t T \<Longrightarrow> packD (length L) (inst (length L) w t)=view (enc E w) t"
 "cr C E R L t T \<Longrightarrow> packD (length L) (inst (length L) w t)=view (enc E w) t"
 by (induction rule:cp_cr.inducts) (auto simp:enc_def args_def intro:pack_wk,metis pack_wk length_map)
lemma cp_long:
 assumes h:"\<And>x. lng (ctx (E x) C) (w x) (Atom (R x))"
 shows "cp C E R L t T \<Longrightarrow> lng (ctx L C) (inst (length L) w t) T"
 "cr C E R L t T \<Longrightarrow> neu (ctx L C) (inst (length L) w t) T"
proof (induction rule:cp_cr.inducts)
 case (cFlex js L x) show ?case by (simp only:inst.simps,rule long_rename(1)[OF h[of x]],rule wk_type,use cFlex in blast)
next
 case (cApp L f A B a) then show ?case by (simp only:inst.simps,blast intro:NApp)
qed (auto simp:ctx_cons ctx_bound intro: LAbs Base NVar)
lemma cp_pt:
 assumes h:"admiss (scopeM (arity E)) v"
 shows "cp C E R L t T \<Longrightarrow> pt C E R v ((!) L) (intern t) T"
 "cr C E R L t T \<Longrightarrow> pt C E R v ((!) L) (intern t) T"
proof (induction rule:cp_cr.inducts)
 case (cLam A L t B)
 have eq: "(!) (A#L)=((!) L)\<langle>0:A\<rangle>" by (rule ext,rename_tac i,case_tac i) auto
 show ?case using cLam.IH by (auto simp:eq intro:pt.pl)
next
 case (cFlex js L x)
 have s: "within (\<lambda>i. i<length (E x)) (v x)" using h by (simp add:admiss_def scopeM_def arity_def)
 show ?case
   apply (simp only:intern.simps,rule pt.ph,rule within_mono[OF s])
   using cFlex by (auto simp:args_def formal_def spine_correct; metis spine_correct nth_map length_map)
next
 case (cApp L f A B a)
 show ?case using cApp by (simp only:intern.simps,blast intro:pt.pa dest:cp_pattern(2))
qed (auto intro:pt.intros)

type_synonym batch = "(ty list \<times> ty \<times> canon \<times> canon) list"
definition erase :: "batch \<Rightarrow> equations" where
 "erase Q=map (\<lambda>(L,T,a,b). (a,b)) Q"
definition miller_input where
 "miller_input C E R Q \<longleftrightarrow> (\<forall>(L,T,a,b)\<in>set Q. cp C E R L a T \<and> cp C E R L b T)"
definition unifies where
 "unifies C E R Q w \<longleftrightarrow> typedSub C E R w \<and>
 (\<forall>(L,T,a,b)\<in>set Q. inst (length L) w a \<simeq> inst (length L) w b)"
lemma erase_patterns: "miller_input C E R Q \<Longrightarrow> patterns (arity E) (erase Q)"
 unfolding miller_input_def patterns_def erase_def
 by (auto simp:Ball_def split:prod.splits intro:cp_pattern(1);blast intro:cp_pattern(1))
lemma erase_typed:
 "miller_input C E R Q \<Longrightarrow> admiss (scopeM (arity E)) v \<Longrightarrow>
 kernel.typedE C E R v (internal (erase Q))"
 unfolding miller_input_def kernel.typedE_def kernel.equation_def internal_def erase_def
 by (auto simp:Ball_def split:prod.splits intro:cp_pt(1);blast intro:cp_pt(1))
lemma cv_square:
 "s \<simeq> t \<Longrightarrow> s \<simeq> a \<Longrightarrow> t \<simeq> b \<Longrightarrow> a \<simeq> b"
 by (meson cv_sym cv_trans)
lemma norm_iff:
 assumes a:"cp C E R L a T" and b:"cp C E R L b T" and w:"typedSub C E R w"
 defines "z \<equiv> normSub C E R w"
 shows "inst (length L) w a \<simeq> inst (length L) w b \<longleftrightarrow> view (enc E z) a=view (enc E z) b"
proof -
 have h:"\<And>x. lng (ctx (E x) C) (z x) (Atom (R x))" unfolding z_def by (rule norm_valid(1)[OF w])
 have k:"\<And>t. inst (length L) w t \<simeq> inst (length L) z t" unfolding z_def by (rule inst_cv[OF norm_valid(2)[OF w]])
 show ?thesis unfolding cp_eval(1)[OF a, of z,symmetric] cp_eval(1)[OF b,of z,symmetric]
  apply (intro iffI)
   apply (rule arg_cong[where f="packD (length L)"])
   apply (rule long_unique(1)[OF cp_long(1)[OF h a] cp_long(1)[OF h b]])
   apply (erule cv_square[OF _ k k])
  by (drule pack_inj) (metis k cv_trans cv_sym)
qed
lemma norm_solves:
 assumes p:"miller_input C E R Q" and s:"unifies C E R Q w"
 shows "solves (arity E) (erase Q) (enc E (normSub C E R w))"
proof -
 have t:"typedSub C E R w" using s by (simp add:unifies_def)
 have h: "\<And>L T a b. (L,T,a,b)\<in>set Q \<Longrightarrow>
   view (enc E (normSub C E R w)) a=view (enc E (normSub C E R w)) b"
 proof -
  fix L T a b assume m:"(L,T,a,b)\<in>set Q"
  have c:"cp C E R L a T" "cp C E R L b T" using p m unfolding miller_input_def by fast+
  show "view (enc E (normSub C E R w)) a=view (enc E (normSub C E R w)) b"
   using s m unfolding norm_iff[OF c t,symmetric] unifies_def by fast
 qed
 show ?thesis using h by (auto simp:solves_def erase_def enc_def arity_def pack_scope)
qed

lemma unpack_solution:
 assumes p:"miller_input C E R Q" and t:"typedSub C E R w" and s:"solves (arity E) (erase Q) (enc E w)"
 shows "unifies C E R Q w"
proof -
 have h:"\<And>L T a b. (L,T,a,b)\<in>set Q \<Longrightarrow> inst (length L) w a \<simeq> inst (length L) w b"
 proof -
  fix L T a b assume m:"(L,T,a,b)\<in>set Q"
  have c:"cp C E R L a T" "cp C E R L b T" using p m unfolding miller_input_def by fast+
  have "view (enc E w) a=view (enc E w) b" using s m unfolding solves_def erase_def by force
  then show "inst (length L) w a \<simeq> inst (length L) w b"
    unfolding cp_eval(1)[OF c(1),of w,symmetric] cp_eval(1)[OF c(2),of w,symmetric]
    by (metis pack_inj rtranclp.rtrancl_refl)
 qed
 show ?thesis unfolding unifies_def using h t by fast
qed
end
