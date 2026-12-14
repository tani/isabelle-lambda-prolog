theory Output imports Input begin
fun safeO where
 "safeO j (Co c)=(c\<notin>range j)"
| "safeO j (Ap a b)=(safeO j a \<and> safeO j b)"
| "safeO j (Lam t)=safeO j t"
| "safeO j _=True"
fun purge where
 "purge j (Co c)=(if c\<in>range j then Par 0 [] else Co c)"
| "purge j (Ap a b)=Ap (purge j a) (purge j b)"
| "purge j (Lam t)=Lam (purge j t)"
| "purge j t=t"
lemma safe_purge: "safeO j (purge j t)" by (induction t) auto
lemma safe_graft: "safeO j (graft d t) \<Longrightarrow> safeO j t" by (induction t) auto
lemma purge_scope: "within P t \<Longrightarrow> within P (purge j t)" by (induction t arbitrary:P) auto
lemma purge_ren: "purge j (ren f t)=ren f (purge j t)" by (induction t arbitrary:f) auto
lemma purge_view:
 "clean j t \<Longrightarrow> view (purge j \<circ> u) t=purge j (view u t)"
 by (induction t) (auto simp:purge_ren)
lemma safe_input:
 "presentation j C E R S Q \<Longrightarrow> \<forall>(a,b)\<in>set (erase Q). clean j a \<and> clean j b"
 unfolding presentation_def erase_def apply (elim conjE)
 apply (erule list_all2_induct) by (auto simp:represents_def split:prod.splits)
lemma safe_output:
 assumes p:"presentation j C E R S Q" and u:"is_mgu ar (erase Q) v"
 shows "safeO j (v x)"
proof -
 have s:"solves ar (erase Q) (purge j \<circ> v)"
  using u safe_input[OF p] unfolding is_mgu_def solves_def
  by (auto simp:Ball_def purge_view split:prod.splits intro:purge_scope)
 have "more_general v (purge j \<circ> v)" using u s unfolding is_mgu_def by blast
 then obtain d where d:"(purge j \<circ> v) x=graft d (v x)" unfolding more_general_def by blast
 have "purge j (v x)=graft d (v x)" using d by simp
 then show ?thesis using safe_purge[of j "v x"] safe_graft by metis
qed

fun quoteO where
 "quoteO j n (Co c)=Var (n+c)"
| "quoteO j n (Ix i)=Var i"
| "quoteO j n (Lam a)=D (quoteO j (Suc n) a)"
| "quoteO j n (Ap f a)=quoteO j n f \<degree> quoteO j n a"
| "quoteO j n (Par x js)=spine js (Var (n+j x))"
definition theta where
 "theta j E K u=closeSub j E (plugD E u (openSub j K Var))"
lemma par_close:
 "parS n w (closeD k t)=closeD k (parS (k+n) w t)"
 by (induction k arbitrary:t) simp_all
lemma quoted:
 assumes h:"inj j"
 shows "ot C K R G t T \<Longrightarrow> safeO j t \<Longrightarrow> within (\<lambda>i. i<n) t \<Longrightarrow>
  parS n (closeSub j K d) (quoteO j n t) \<simeq> readD n d t"
proof (induction arbitrary:n rule:ot.induct)
 case (opm G js x)
 have a:"\<forall>i\<in>set js. i<n" "length (K x)=length js" using opm by (auto,metis length_map)
 have r:"parS n (closeSub j K d) (Var (n+j x))=rn ((+) n) (closeD (length js) (d x))"
   by (simp add:closeSub_def h a)
 show ?case unfolding quoteO.simps readD.simps par_spine[OF a(1)] r by (rule spine_beta)
next
 case (ol G A b B)
 show ?case unfolding quoteO.simps readD.simps parS.simps by (rule cv_ABS,rule ol.IH) (use ol.prems in \<open>auto simp:allow_less\<close>)
next
 case (oa G f A B a)
 show ?case unfolding quoteO.simps readD.simps parS.simps by (rule cv_APP) (use oa in \<open>auto simp only:safeO.simps within.simps\<close>)
qed (auto simp:closeSub_def)

lemma par_id: "parS n Var t=t" by (induction t arbitrary:n) auto
lemma ident:
 "inj j \<Longrightarrow> substitution j K R (sig j C K R) Var"
 by (auto simp:substitution_def sig_def)
lemma compose_read:
 assumes h:"inj j" and o1:"ot C K R G t T" "safeO j t" "within (\<lambda>i. i<n) t"
 shows "parS n (closeSub j K d) (readD n (openSub j K Var) t) \<simeq> readD n d t"
proof -
 have q:"quoteO j n t \<simeq> parS n (closeSub j K (openSub j K Var)) (quoteO j n t)"
 proof -
  have "parS n Var (quoteO j n t) \<simeq> parS n (closeSub j K (openSub j K Var)) (quoteO j n t)"
    by (rule par_cong,rule reopen[OF h ident[OF h,where R=R and C=C]])
  then show ?thesis by (simp only:par_id)
 qed
 have r:"quoteO j n t \<simeq> readD n (openSub j K Var) t" by (rule cv_trans[OF q quoted[OF h o1]])
 show ?thesis by (rule cv_trans[OF par_cv[OF cv_sym[OF r]] quoted[OF h o1]])
qed

lemma theta_apply:
 assumes h:"inj j" and ou:"out C E R K u" and sa:"\<And>x. safeO j (u x)"
 shows "parS 0 (closeSub j K d) (theta j E K u i) \<simeq> closeSub j E (plugD E u d) i"
proof (cases "i\<in>range j")
 case False then show ?thesis by (simp add:theta_def closeSub_def)
next
 case True then obtain x where x:"i=j x" by auto
 have a:"ot C K R (formal E x) (u x) (Atom (R x))" "within (\<lambda>i. i<length (E x)) (u x)"
   using ou unfolding out_def by blast+
 have eq:"\<And>v. closeSub j E v i=closeD (length (E x)) (v x)" by (simp add:closeSub_def x h)
 show ?thesis unfolding theta_def eq plugD_def par_close add_0_right
  by (rule close_cv[OF compose_read[OF h a(1) sa a(2)]])
qed

lemma closeSub_cv:
 assumes h:"inj j" and w:"\<And>x. v x \<simeq> w x"
 shows "closeSub j E v i \<simeq> closeSub j E w i"
proof (cases "i\<in>range j")
 case True then obtain x where x:"i=j x" by auto
 show ?thesis unfolding x closeSub_def fill_in[OF h] by (rule close_cv[OF w])
qed (simp add:closeSub_def)
end
