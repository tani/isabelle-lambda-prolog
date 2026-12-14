theory Long imports STLC begin
fun rn :: "(nat \<Rightarrow> nat) \<Rightarrow> dB \<Rightarrow> dB" where
 "rn f (Var i) = Var (f i)"
| "rn f (a \<degree> b) = rn f a \<degree> rn f b"
| "rn f (D a) = D (rn (up f) a)"
lemma rnl: "rn (\<lambda>i. if i<k then i else Suc i) a = lift a k"
proof (induction a arbitrary: k)
 case (Abs a)
 have "up (\<lambda>i. if i<k then i else Suc i) = (\<lambda>i. if i<Suc k then i else Suc i)"
   by (rule ext, rename_tac i, case_tac i) auto
 then show ?case by (simp add: Abs.IH)
qed auto
lemma rnS[simp]: "rn Suc a=lift a 0" using rnl[of 0 a] by simp
lemma rn_comp: "rn f (rn g t)=rn (f \<circ> g) t"
 by (induction t arbitrary:f g) (simp_all add: up_comp)
lemma rn_lift: "rn (up f) (lift t 0)=lift (rn f t) 0"
proof -
 have "up f \<circ> Suc=Suc \<circ> f" by auto
 then show ?thesis by (simp only: rnS[symmetric] rn_comp)
qed
lemma rn_type: "G \<turnstile> t : T \<Longrightarrow> (\<And>i. H (f i)=G i) \<Longrightarrow> H \<turnstile> rn f t : T"
proof (induction arbitrary: H f rule: typing.induct)
 case (Abs G A t B)
 show ?case by (simp,rule typing.Abs,rule Abs.IH,rename_tac i,case_tac i) (simp_all add: Abs.prems)
qed auto
lemma sub_rn:
 "f k=k \<Longrightarrow> (\<And>i. i<k \<Longrightarrow> f i=g i) \<Longrightarrow> (\<And>i. k\<le>i \<Longrightarrow> f (Suc i)=Suc (g i)) \<Longrightarrow>
 (\<And>i. i<k \<Longrightarrow> g i<k) \<Longrightarrow> (\<And>i. k\<le>i \<Longrightarrow> k\<le>g i) \<Longrightarrow>
 rn g (t[u/k]) = (rn f t)[rn g u/k]"
proof (induction t arbitrary: k f g u)
 case (Var i)
 show ?case
 proof (cases i k rule: linorder_cases)
  case less then show ?thesis using Var.prems by simp
 next
  case equal then show ?thesis using Var.prems by simp
 next
  case greater then obtain j where a: "i=Suc j" "k\<le>j" by (cases i) auto
  show ?thesis using a Var.prems(3,5)[OF a(2)] by simp
 qed
next
 case (Abs t)
 show ?case
   apply (simp only: subst.simps rn.simps)
   apply (subst Abs.IH[where f="up f"])
   apply (auto simp: rn_lift Abs.prems)
   apply (rename_tac i, case_tac i, simp_all add: Abs.prems)+
   done
qed simp
lemma rn_beta: "beta s t \<Longrightarrow> beta (rn f s) (rn f t)"
proof (induction arbitrary: f rule: beta.induct)
 case (beta s t)
 have "rn f (s[t/0])=(rn (up f) s)[rn f t/0]" by (rule sub_rn) auto
 then show ?case by simp
qed auto
lemma rn_eta: "eta s t \<Longrightarrow> eta (rn f s) (rn f t)"
proof (induction arbitrary:f rule: eta.induct)
 case (eta s dummy)
 have h: "rn (up f) s = lift (rn f (s[dummy/0])) 0"
   by (simp only: rn_lift[symmetric] lift_subst_dummy[OF eta.hyps])
 show ?case using eta.eta[of "lift (rn f (s[dummy/0])) 0" dummy] by (simp add:h del:lift_subst)
qed auto
lemma rn_cv: "s \<simeq> t \<Longrightarrow> rn f s \<simeq> rn f t"
 by (induction rule:rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl rn_beta rn_eta)
lemma ext_red: "beta (lift (D t) 0 \<degree> Var 0) t"
proof -
 have h: "\<And>i. (lift t (Suc i))[Var i/i] = t"
   by (induction t) (auto simp:subst_Var split:if_splits)
 show ?thesis using beta.beta[of "lift t (Suc 0)" "Var 0"] by (simp only: lift.simps h add_0_left One_nat_def)
qed
lemma D_inject: "D s \<simeq> D t \<Longrightarrow> s \<simeq> t"
proof -
 assume h: "D s \<simeq> D t"
 have "lift (D s) 0 \<degree> Var 0 \<simeq> lift (D t) 0 \<degree> Var 0"
   using cv_APP[OF rn_cv[OF h, of Suc] rtranclp.rtrancl_refl, of "Var 0"] by (simp only: rnS)
 then show ?thesis by (meson ext_red cv_step beta_in cv_trans cv_sym)
qed

inductive lng :: "env \<Rightarrow> dB \<Rightarrow> ty \<Rightarrow> bool" and neu :: "env \<Rightarrow> dB \<Rightarrow> ty \<Rightarrow> bool" where
 LAbs: "lng (G\<langle>0:A\<rangle>) t B \<Longrightarrow> lng G (D t) (Arr A B)"
| Base: "neu G t (Atom a) \<Longrightarrow> lng G t (Atom a)"
| NVar: "G i=T \<Longrightarrow> neu G (Var i) T"
| NApp: "neu G s (Arr A B) \<Longrightarrow> lng G t A \<Longrightarrow> neu G (s \<degree> t) B"
lemma long_type: "lng G t T \<Longrightarrow> G \<turnstile> t : T" "neu G t T \<Longrightarrow> G \<turnstile> t : T"
 by (induction rule: lng_neu.inducts) auto
lemma long_rename:
 "lng G t T \<Longrightarrow> (\<And>i. H (f i)=G i) \<Longrightarrow> lng H (rn f t) T"
 "neu G t T \<Longrightarrow> (\<And>i. H (f i)=G i) \<Longrightarrow> neu H (rn f t) T"
proof (induction arbitrary:H f and H f rule: lng_neu.inducts)
 case (LAbs G A t B)
 show ?case by (simp only: rn.simps,rule lng_neu.LAbs,rule LAbs.IH,rename_tac i,case_tac i) (simp_all add: LAbs.prems)
next
 case (NApp G s A B t) show ?case by (simp only:rn.simps,rule lng_neu.NApp[where A=A],rule NApp.IH(1),rule NApp.prems,rule NApp.IH(2),rule NApp.prems)
qed (auto intro: Base NVar)

fun rigid :: "dB \<Rightarrow> bool" where
 "rigid (Var i) = True" | "rigid (D t)=False" | "rigid (s \<degree> t)=rigid s"
lemma neutral_rigid: "neu G t T \<Longrightarrow> rigid t" by (induction t arbitrary:T) (auto elim:neu.cases)
lemma rigid_step: "BE s t \<Longrightarrow> rigid s \<Longrightarrow> rigid t"
 by (induction s arbitrary:t) auto
lemma var_star: "BE\<^sup>*\<^sup>* (Var i) t \<Longrightarrow> t=Var i" by (induction rule:rtranclp_induct) auto
lemma rigid_star:
 "BE\<^sup>*\<^sup>* (f \<degree> x) t \<Longrightarrow> rigid f \<Longrightarrow> \<exists>g y. t=g \<degree> y \<and> rigid g \<and> BE\<^sup>*\<^sup>* f g \<and> BE\<^sup>*\<^sup>* x y"
proof (induction rule:rtranclp_induct)
 case base then show ?case by auto
next
 case (step t u)
 then obtain g y where h: "t=g \<degree> y" "rigid g" "BE\<^sup>*\<^sup>* f g" "BE\<^sup>*\<^sup>* x y" by blast
 have c: "(\<exists>z. BE g z \<and> u=z \<degree> y) \<or> (\<exists>z. BE y z \<and> u=g \<degree> z)" using step.hyps(2) h(1,2) by auto
 show ?case using c h(2-4) by (blast intro: rigid_step rtranclp.rtrancl_into_rtrancl)
qed
lemma var_cv: "Var i \<simeq> Var j \<Longrightarrow> i=j" by (metis join_BE var_star dB.inject)
lemma impossible: "Var i \<simeq> f \<degree> a \<Longrightarrow> rigid f \<Longrightarrow> False" by (metis join_BE var_star rigid_star dB.distinct)
lemma common: "BE\<^sup>*\<^sup>* s u \<Longrightarrow> BE\<^sup>*\<^sup>* t u \<Longrightarrow> s \<simeq> t" by (meson cv_red cv_sym cv_trans)
lemma app_cv: "f \<degree> a \<simeq> g \<degree> b \<Longrightarrow> rigid f \<Longrightarrow> rigid g \<Longrightarrow> f \<simeq> g \<and> a \<simeq> b"
 by (drule join_BE,auto dest!: rigid_star intro: common)
lemma long_unique:
 "lng G t T \<Longrightarrow> lng G u T \<Longrightarrow> t \<simeq> u \<Longrightarrow> t=u"
 "neu G t T \<Longrightarrow> neu G u U \<Longrightarrow> t \<simeq> u \<Longrightarrow> t=u \<and> T=U"
proof (induction arbitrary:u and u U rule:lng_neu.inducts)
 case (LAbs G A t B)
 obtain v where v:"u=D v" "lng (G\<langle>0:A\<rangle>) v B" using LAbs.prems(1) by (cases rule:lng.cases) auto
 show ?case using LAbs.prems(2) v by (metis LAbs.IH D_inject)
next
 case (Base G t a)
 from Base.prems(1) show ?case using Base.IH Base.prems(2) by (cases rule:lng.cases) auto
next
 case (NVar G i T)
 from NVar.prems(1) show ?case using NVar.prems(2) NVar.hyps
   by (cases rule:neu.cases) (metis var_cv,metis impossible neutral_rigid)
next
 case (NApp G s A B t)
 from NApp.prems(1) show ?case using NApp.prems(2)
   apply (cases rule:neu.cases)
    apply (meson impossible cv_sym neutral_rigid NApp.hyps)
   using NApp.IH NApp.hyps by (fastforce simp only: dB.inject type.inject dest: app_cv[OF _ neutral_rigid neutral_rigid])
qed

lemma eta_expand: "t \<simeq> D (lift t 0 \<degree> Var 0)"
 by (rule cv_sym,rule cv_step,rule eta_in) (use eta.eta[of "lift t 0" "t"] in simp)
lemma expand_long: "neu G t T \<Longrightarrow> \<exists>u. lng G u T \<and> t \<simeq> u"
proof (induction T arbitrary:G t rule: LambdaType.type.induct)
 case (Atom a) then show ?case by (blast intro: Base)
next
 case (Fun A B)
 let ?H = "G\<langle>0:A\<rangle>"
 have n: "neu ?H (lift t 0) (Arr A B)"
   using long_rename(2)[OF Fun.prems,where H="?H" and f=Suc] by (simp only: rnS, simp)
 obtain a where a: "lng ?H a A" "Var 0 \<simeq> a" using Fun.IH(1)[OF NVar[of ?H 0 A]] by (simp only:shift_eq[OF refl],blast)
 obtain b where b: "lng ?H b B" "lift t 0 \<degree> a \<simeq> b" using Fun.IH(2)[OF NApp[OF n a(1)]] by blast
 have "lift t 0 \<degree> Var 0 \<simeq> b" by (rule cv_trans[OF _ b(2)]) (rule cv_APP,rule rtranclp.rtrancl_refl,rule a(2))
 then show ?case using b(1) by (blast intro: LAbs cv_trans[OF eta_expand] cv_ABS)
qed
lemma expand_nf:
 "G \<turnstile> t : T \<Longrightarrow> (\<forall>r. \<not>BE t r) \<Longrightarrow>
 (\<exists>u. lng G u T \<and> t \<simeq> u) \<and> ((\<forall>s. t\<noteq>D s) \<longrightarrow> (\<exists>u. neu G u T \<and> t \<simeq> u))"
proof (induction rule:typing.induct)
 case (Var G i T) then show ?case by (blast intro:NVar expand_long)
next
 case (Abs G A t B)
 then show ?case by (blast intro: LAbs cv_ABS)
next
 case (App G f A B t)
 have h: "\<forall>s. f\<noteq>D s" using App.prems by force
 obtain g where g: "neu G g (Arr A B)" "f \<simeq> g" using App.IH(1) h App.prems by blast
 obtain a where a: "lng G a A" "t \<simeq> a" using App.IH(2) App.prems by blast
 have c: "f \<degree> t \<simeq> g \<degree> a" by (rule cv_APP[OF g(2) a(2)])
 show ?case using c NApp[OF g(1) a(1)] expand_long[OF NApp[OF g(1) a(1)]] by (blast intro: cv_trans)
qed
definition canonNF where "canonNF G T t = (THE n. lng G n T \<and> t \<simeq> n)"
lemma canonNF_ok:
 assumes h: "G \<turnstile> t : T"
 shows "lng G (canonNF G T t) T \<and> t \<simeq> canonNF G T t"
proof -
 have s: "t \<simeq> nf t" "\<forall>r. \<not> BE (nf t) r" using nf_correct[OF h] unfolding nf_rel_def by (blast intro:cv_red)+
 obtain n where n: "lng G n T" "t \<simeq> n"
  using expand_nf[OF nf_typed[OF h] s(2)] s(1) by (blast intro:cv_trans)
 show ?thesis unfolding canonNF_def by (rule theI[of _ n]) (blast intro: n long_unique(1)[OF _ n(1)] cv_trans[OF cv_sym n(2)])+
qed
end
