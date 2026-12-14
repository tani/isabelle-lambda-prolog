theory STLC imports "HOL-Proofs-Lambda.Eta" "HOL-Proofs-Lambda.StrongNorm" "LP_Base.Canonical" begin
type_synonym ty = "LambdaType.type"
type_synonym env = "nat \<Rightarrow> ty"
abbreviation BE where "BE \<equiv> sup beta eta"
abbreviation conv (infix "\<simeq>" 48) where "s \<simeq> t \<equiv> (sup BE (BE\<inverse>\<inverse>))\<^sup>*\<^sup>* s t"
abbreviation D where "D \<equiv> Lambda.Abs"
abbreviation Arr where "Arr \<equiv> LambdaType.Fun"
lemma beta_in: "beta s t \<Longrightarrow> BE s t" by auto
lemma eta_in: "eta s t \<Longrightarrow> BE s t" by auto

lemma unlift_type:
 "G\<langle>k:U\<rangle> \<turnstile> lift t k : T \<Longrightarrow> G \<turnstile> t : T"
proof (induction t arbitrary: G k T)
 case (Var i) then show ?case by (auto split: if_splits)
next
 case (App s t) then show ?case by auto
next
 case (Abs t) then show ?case by (auto simp: shift_commute)
qed

lemma eta_preservation: "eta s t \<Longrightarrow> G \<turnstile> s : T \<Longrightarrow> G \<turnstile> t : T"
proof (induction arbitrary: G T rule: eta.induct)
 case (eta s dummy)
 then obtain U V where a: "T=Arr U V" "G\<langle>0:U\<rangle> \<turnstile> s : T" by auto
 show ?case by (rule unlift_type[where k=0 and U=U], simp add: lift_subst_dummy eta.hyps a(2) del: lift_subst)
qed auto
theorem preservation: "BE s t \<Longrightarrow> G \<turnstile> s : T \<Longrightarrow> G \<turnstile> t : T"
 by (blast intro: subject_reduction eta_preservation)
theorem preservation_star: "BE\<^sup>*\<^sup>* s t \<Longrightarrow> G \<turnstile> s : T \<Longrightarrow> G \<turnstile> t : T"
 by (induction rule: rtranclp_induct) (auto intro: preservation)

lemma eta_shrinks: "eta s t \<Longrightarrow> size t < size s"
proof (induction rule: eta.induct)
 case (eta s dummy)
 have h: "\<And>k. size (lift t k) = size t" for t
   by (induction t) (auto split: if_splits)
 show ?case using h[of "s[dummy/0]" 0] by (simp add: lift_subst_dummy eta.hyps del: lift_subst)
qed auto

lemma be_l: "BE\<^sup>*\<^sup>* s t \<Longrightarrow> BE\<^sup>*\<^sup>* (s \<degree> u) (t \<degree> u)"
 by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl)
lemma be_r: "BE\<^sup>*\<^sup>* s t \<Longrightarrow> BE\<^sup>*\<^sup>* (u \<degree> s) (u \<degree> t)"
 by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl)
lemma be_d: "BE\<^sup>*\<^sup>* s t \<Longrightarrow> BE\<^sup>*\<^sup>* (D s) (D t)"
 by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl)
lemma eta_sub: "eta\<^sup>*\<^sup>* s t \<Longrightarrow> BE\<^sup>*\<^sup>* s t"
 by (induction rule: rtranclp_induct) (blast intro: rtranclp.rtrancl_into_rtrancl)+

definition leads where "leads s t \<longleftrightarrow> (\<exists>v. beta s v \<and> BE\<^sup>*\<^sup>* v t)"
lemma leads_beta: "beta s t \<Longrightarrow> leads s t" by (auto simp: leads_def)
lemma leads_appL: "leads s t \<Longrightarrow> leads (s \<degree> v) (t \<degree> v)"
 unfolding leads_def by (blast intro: be_l)
lemma leads_appR: "leads s t \<Longrightarrow> leads (v \<degree> s) (v \<degree> t)"
 unfolding leads_def by (blast intro: be_r)
lemma leads_abs: "leads s t \<Longrightarrow> leads (D s) (D t)"
 unfolding leads_def by (blast intro: be_d)
lemma leads_wrap: "\<not>free s 0 \<Longrightarrow> beta (s[u/0]) t \<Longrightarrow> leads (D (s \<degree> Var 0)) t"
proof -
 assume h: "\<not>free s 0" "beta (s[u/0]) t"
 have b: "beta s (lift t 0)" using lift_preserves_beta[OF h(2), of 0]
   by (simp add: lift_subst_dummy h del: lift_subst)
 have e: "eta (D (lift t 0 \<degree> Var 0)) t"
   using eta.eta[of "lift t 0" u] by simp
 show ?thesis unfolding leads_def by (rule exI[of _ "D (lift t 0 \<degree> Var 0)"], intro conjI, rule beta.abs,rule beta.appL,rule b, rule r_into_rtranclp,rule eta_in,rule e)
qed

lemma eta_head: "eta s (D b) \<Longrightarrow> leads (s \<degree> a) (b[a/0])"
proof (induction s "D b" rule: eta.induct)
 case (eta s dummy)
 have "s[a/0] = D b" using eta by (metis subst_not_free)
 then have bb: "beta (D (s \<degree> Var 0) \<degree> a) (D b \<degree> a)" using beta.beta[of "s \<degree> Var 0" a] by simp
 show ?case unfolding leads_def by (insert bb, rule exI[of _ "D b \<degree> a"],intro conjI,assumption,rule r_into_rtranclp,rule beta_in,rule beta.beta)
next
 case (abs s) then show ?case unfolding leads_def
    by (meson beta.beta eta_subst eta_in r_into_rtranclp)
qed
lemma eta_arg: "eta s t \<Longrightarrow> leads (D b \<degree> s) (b[t/0])"
 unfolding leads_def by (meson beta.beta eta_sub rtrancl_eta_subst)

lemma crossL: "eta a b \<Longrightarrow> beta s t \<Longrightarrow> leads (a \<degree> s) (b \<degree> t)" unfolding leads_def by (intro exI[of _ "a \<degree> t"] conjI,rule beta.appR,assumption,rule r_into_rtranclp,rule eta_in,rule eta.appL,assumption)
lemma crossR: "eta a b \<Longrightarrow> beta s t \<Longrightarrow> leads (s \<degree> a) (t \<degree> b)" unfolding leads_def by (intro exI[of _ "t \<degree> a"] conjI,rule beta.appL,assumption,rule r_into_rtranclp,rule eta_in,rule eta.appR,assumption)
lemma strict_swap: "eta s t \<Longrightarrow> beta t u \<Longrightarrow> leads s u"
proof (induction arbitrary: u rule: eta.induct)
 case (eta s dummy) then show ?case by (rule leads_wrap)
next
 case (appL s t a)
 from appL.prems show ?case using appL.hyps appL.IH
    by (auto intro: leads_appL crossL eta_head)
next
 case (appR s t a)
 from appR.prems show ?case using appR.hyps appR.IH
    by (auto intro: leads_appR crossR eta_arg)
next
 case (abs s t) then show ?case by (blast intro: leads_abs)
qed
lemma delay: "eta\<^sup>*\<^sup>* s t \<Longrightarrow> beta t u \<Longrightarrow> leads s u"
proof (induction rule: converse_rtranclp_induct)
 case base then show ?case by (rule leads_beta)
next
 case (step x y)
 then obtain v where "beta y v" "BE\<^sup>*\<^sup>* v u" unfolding leads_def by blast
 then show ?case using strict_swap[OF step.hyps(1)] unfolding leads_def
   by (blast intro: rtranclp_trans)
qed
lemma sn_down: "BE\<^sup>*\<^sup>* t u \<Longrightarrow> termip BE t \<Longrightarrow> termip BE u"
 by (induction rule: rtranclp_induct) (blast dest: accp_downward)+
lemma sn_add_eta: assumes "termip beta s" shows "\<forall>t. eta\<^sup>*\<^sup>* s t \<longrightarrow> termip BE t"
proof (rule accp_induct[OF assms],intro allI impI)
 fix s t assume "termip beta s" and bigIH: "\<forall>y. beta\<inverse>\<inverse> y s \<longrightarrow> (\<forall>t. eta\<^sup>*\<^sup>* y t \<longrightarrow> termip BE t)"
 assume "eta\<^sup>*\<^sup>* s t" then show "termip BE t"
 proof (induction t rule: measure_induct_rule[where f=size])
  case (less t)
  show ?case
  proof (rule accpI)
   fix u assume "BE\<inverse>\<inverse> u t"
   then consider "beta t u" | "eta t u" by auto
   then show "termip BE u"
   proof cases
    case 1
    then obtain r where "beta s r" "BE\<^sup>*\<^sup>* r u" using delay[OF less.prems] unfolding leads_def by blast
    then show ?thesis using bigIH by (blast intro: sn_down)
   next
    case 2 then show ?thesis by (meson less.IH less.prems eta_shrinks rtranclp.rtrancl_into_rtrancl)
   qed
  qed
 qed
qed
theorem strong_normalization: "G \<turnstile> t : T \<Longrightarrow> termip BE t"
 by (meson type_implies_termi sn_add_eta rtranclp.rtrancl_refl)

lemma join_BE: "s \<simeq> t \<Longrightarrow> \<exists>z. BE\<^sup>*\<^sup>* s z \<and> BE\<^sup>*\<^sup>* t z"
 using confluent_beta_eta unfolding Church_Rosser_confluent[symmetric] Church_Rosser_def by blast
lemma cv_step: "BE s t \<Longrightarrow> s \<simeq> t" by (blast intro: r_into_rtranclp)
lemma cv_trans[trans]: "s \<simeq> t \<Longrightarrow> t \<simeq> u \<Longrightarrow> s \<simeq> u" by (rule rtranclp_trans)
lemma cv_red: "BE\<^sup>*\<^sup>* s t \<Longrightarrow> s \<simeq> t"
 by (induction rule: rtranclp_induct) (blast intro: cv_trans cv_step)+
lemma cv_sym: "s \<simeq> t \<Longrightarrow> t \<simeq> s"
 by (induction rule: rtranclp_induct) (blast intro: rtranclp_trans r_into_rtranclp)+
lemma cv_APP: "s \<simeq> t \<Longrightarrow> a \<simeq> b \<Longrightarrow> s \<degree> a \<simeq> t \<degree> b"
 by (rule cv_trans[where t="t \<degree> a"]) (meson join_BE be_l cv_red cv_sym cv_trans, meson join_BE be_r cv_red cv_sym cv_trans)
lemma cv_ABS: "s \<simeq> t \<Longrightarrow> D s \<simeq> D t" by (meson join_BE be_d cv_red cv_sym cv_trans)
definition nf_rel where "nf_rel t n \<longleftrightarrow> BE\<^sup>*\<^sup>* t n \<and> (\<forall>u. \<not> BE n u)"
definition nf where "nf t = (THE n. nf_rel t n)"
lemma nf_ex: "termip BE t \<Longrightarrow> \<exists>n. nf_rel t n"
 by (erule accp_induct) (unfold nf_rel_def, blast intro: converse_rtranclp_into_rtranclp)
lemma stuck: "BE\<^sup>*\<^sup>* s t \<Longrightarrow> (\<forall>u. \<not> BE s u) \<Longrightarrow> s=t"
 by (erule converse_rtranclpE) blast+
lemma nf_unique: "nf_rel s n \<Longrightarrow> nf_rel t m \<Longrightarrow> s \<simeq> t \<Longrightarrow> n=m"
 unfolding nf_rel_def apply (elim conjE)
 subgoal premises h using join_BE[OF cv_trans[OF cv_sym[OF cv_red[OF h(2)]] cv_trans[OF h(1) cv_red[OF h(4)]]]] h(3,5) by (metis stuck) done
lemma nf_correct: "G \<turnstile> t : T \<Longrightarrow> nf_rel t (nf t)"
 unfolding nf_def by (rule theI') (meson nf_ex strong_normalization nf_unique rtranclp.rtrancl_refl ex1I)
lemma nf_typed: "G \<turnstile> t : T \<Longrightarrow> G \<turnstile> nf t : T"
 using nf_correct preservation_star unfolding nf_rel_def by blast
theorem conversion_iff: "G \<turnstile> s : S \<Longrightarrow> H \<turnstile> t : T \<Longrightarrow> (s \<simeq> t \<longleftrightarrow> nf s=nf t)"
proof -
 assume a: "G \<turnstile> s : S" and b: "H \<turnstile> t : T"
 have c: "s \<simeq> nf s" "t \<simeq> nf t" using nf_correct[OF a] nf_correct[OF b] unfolding nf_rel_def by (blast intro:cv_red)+
 show ?thesis by (intro iffI,rule nf_unique[OF nf_correct[OF a] nf_correct[OF b]],assumption) (metis c cv_trans cv_sym)
qed
end
