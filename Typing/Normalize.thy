theory Normalize imports Decode begin
fun rootB where
 "rootB (D t) a=[t[a/0]]" | "rootB _ a=[]"
fun rootE where
 "rootE (t \<degree> Var i)=(if i=0 \<and> \<not>free t 0 then [t[Var 1/0]] else [])"
| "rootE _=[]"
fun red :: "dB \<Rightarrow> dB list" where
 "red (Var i)=[]"
| "red (D t)=rootE t @ map D (red t)"
| "red (f \<degree> a)=rootB f a @ map (\<lambda>u. u \<degree> a) (red f) @ map (\<lambda>u. f \<degree> u) (red a)"
lemma roots:
 "u\<in>set (rootB f a) \<Longrightarrow> beta (f \<degree> a) u"
 "u\<in>set (rootE t) \<Longrightarrow> eta (D t) u"
 by (cases f,auto,induction t rule:rootE.induct,auto split:if_splits)
lemma red_BE: "u\<in>set (red t) \<Longrightarrow> BE t u"
 by (induction t arbitrary:u) (auto dest:roots)
lemma BE_red: "BE t u \<Longrightarrow> u\<in>set (red t)"
proof -
 assume "BE t u"
 then consider "beta t u" | "eta t u" by auto
 then show ?thesis
 proof cases
  case 1 then show ?thesis by (induction rule:beta.induct) auto
 next
  case 2 then show ?thesis by (induction rule:eta.induct) auto
 qed
qed

partial_function (tailrec) normalize :: "dB \<Rightarrow> dB" where
 "normalize t=(case red t of [] \<Rightarrow> t | u#_ \<Rightarrow> normalize u)"
declare normalize.simps[code]
lemma normalize_rel: "termip BE t \<Longrightarrow> nf_rel t (normalize t)"
proof (erule accp_induct)
 fix x assume h:"\<forall>y. BE\<inverse>\<inverse> y x \<longrightarrow> nf_rel y (normalize y)"
 show "nf_rel x (normalize x)"
 proof (cases "red x")
  case Nil
  have "\<forall>y. \<not>BE x y" using BE_red Nil by force
  then show ?thesis by (subst normalize.simps) (simp add:Nil nf_rel_def)
 next
  case (Cons y ys)
  have r:"BE x y" by (rule red_BE) (simp add:Cons)
  have "nf_rel y (normalize y)" using h r by blast
  then show ?thesis by (subst normalize.simps) (simp only:Cons list.case nf_rel_def,blast intro:converse_rtranclp_into_rtranclp[where r=BE,OF r])
 qed
qed
theorem normalize_correct:
 "G \<turnstile> t : T \<Longrightarrow> normalize t=nf t"
 by (rule nf_unique[OF normalize_rel[OF strong_normalization] nf_correct]) auto

fun domainT where "domainT (Arr A B)=A" | "domainT (Atom i)=Atom i"
fun resultT where "resultT (Arr A B)=B" | "resultT (Atom i)=Atom i"
fun headT where
 "headT G (Var i)=G i"
| "headT G (s \<degree> t)=resultT (headT G s)"
| "headT G (D t)=Atom 0"
fun expandD where
 "expandD (Atom a) t=t"
| "expandD (Arr A B) t=D (expandD B (lift t 0 \<degree> expandD A (Var 0)))"
lemma expandD_correct:
 "neu G t T \<Longrightarrow> lng G (expandD T t) T \<and> t \<simeq> expandD T t"
proof (induction T arbitrary:G t rule:LambdaType.type.induct)
 case (Atom a) then show ?case by (auto intro:Base)
next
 case (Fun A B)
 let ?H="G\<langle>0:A\<rangle>"
 have n:"neu ?H (lift t 0) (Arr A B)" using long_rename(2)[OF Fun.prems,where H="?H" and f=Suc] by (simp only:rnS,simp)
 have a:"lng ?H (expandD A (Var 0)) A \<and> Var 0 \<simeq> expandD A (Var 0)" by (rule Fun.IH(1),rule NVar,simp)
 note b=Fun.IH(2)[OF NApp[OF n conjunct1[OF a]]]
 show ?case unfolding expandD.simps
   by (rule conjI,rule LAbs[OF conjunct1[OF b]],rule cv_trans[OF eta_expand],rule cv_ABS,
       rule cv_trans[OF _ conjunct2[OF b]],rule cv_APP[OF rtranclp.rtrancl_refl conjunct2[OF a]])
qed
fun decorate :: "env \<Rightarrow> dB \<Rightarrow> ty \<Rightarrow> bool \<Rightarrow> dB" where
 "decorate G (D t) T b=D (decorate (G\<langle>0:domainT T\<rangle>) t (resultT T) True)"
| "decorate G (Var i) T b=(if b then expandD T (Var i) else Var i)"
| "decorate G (f \<degree> a) T b=
  (let F=headT G f; u=decorate G f F False \<degree> decorate G a (domainT F) True
   in if b then expandD T u else u)"
lemma decorate_ok:
 "G \<turnstile> t : T \<Longrightarrow> (\<forall>r. \<not> BE t r) \<Longrightarrow>
 (lng G (decorate G t T True) T \<and> t \<simeq> decorate G t T True) \<and>
 ((\<forall>s. t\<noteq>D s) \<longrightarrow> headT G t=T \<and> neu G (decorate G t T False) T \<and> t \<simeq> decorate G t T False)"
proof (induction rule:typing.induct)
 case (Var G i T)
 have h:"neu G (Var i) T" by (rule NVar,rule Var.hyps)
 show ?case using h expandD_correct[OF h] Var.hyps by (auto simp only:decorate.simps headT.simps if_True if_False)
next
 case (Abs G A t B)
 have nf:"\<forall>r. \<not>BE t r" using Abs.prems by blast
 show ?case using Abs.IH[OF nf] by (simp only:decorate.simps domainT.simps resultT.simps,blast intro:LAbs cv_ABS)
next
 case (App G f A B a)
 have h:"\<forall>s. f\<noteq>D s" using App.prems by force
 have nf:"\<forall>r. \<not>BE f r" "\<forall>r. \<not>BE a r" using App.prems by blast+
 let ?g="decorate G f (Arr A B) False"
 let ?b="decorate G a A True"
 have g:"headT G f=Arr A B" "neu G ?g (Arr A B)" "f \<simeq> ?g" using App.IH(1)[OF nf(1)] h by blast+
 have a:"lng G ?b A" "a \<simeq> ?b" using App.IH(2)[OF nf(2)] by blast+
 have u:"neu G (?g \<degree> ?b) B" by (rule NApp[OF g(2) a(1)])
 have v:"f \<degree> a \<simeq> ?g \<degree> ?b" by (rule cv_APP[OF g(3) a(2)])
 show ?case using u v expandD_correct[OF u]
   by (simp only:decorate.simps Let_def headT.simps g(1) domainT.simps resultT.simps if_True if_False,blast intro:cv_trans)
qed

definition longForm where "longForm G T t=decorate G (normalize t) T True"
theorem longForm_correct:
 assumes t:"G \<turnstile> s : T"
 shows "longForm G T s=canonNF G T s"
proof -
 have h:"s \<simeq> nf s" "\<forall>r. \<not> BE (nf s) r" using nf_correct[OF t] unfolding nf_rel_def by (blast intro:cv_red)+
 show ?thesis unfolding longForm_def normalize_correct[OF t]
   using decorate_ok[OF nf_typed[OF t] h(2)] h(1) canonNF_ok[OF t] by (meson long_unique(1) cv_trans cv_sym)
qed
end
