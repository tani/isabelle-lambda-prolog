theory Input imports Raw begin
type_synonym rawEq = "ty list \<times> ty \<times> dB \<times> dB"
type_synonym source = "rawEq list"

definition represents where
 "represents j C E R L T t a \<longleftrightarrow>
    cp C E R L a T \<and> clean j a \<and> ctx L (sig j C E R) \<turnstile> t : T \<and>
    nf t=nf (codeD j (length L) a)"
fun presents where
 "presents j C E R (L,T,s,t) (U,B,a,b) =
  (U=L \<and> B=T \<and> represents j C E R L T s a \<and> represents j C E R L T t b)"
definition presentation where
 "presentation j C E R S Q \<longleftrightarrow> inj j \<and> list_all2 (presents j C E R) S Q"
definition rawSol where
 "rawSol j E R H S s \<longleftrightarrow> substitution j E R H s \<and>
     (\<forall>(L,T,a,b)\<in>set S. parS (length L) s a \<simeq> parS (length L) s b)"
definition agrees where "agrees j C H \<longleftrightarrow> (\<forall>i. i\<notin>range j \<longrightarrow> H i=C i)"

lemma presented_input:
 "presentation j C E R S Q \<Longrightarrow> agrees j C H \<Longrightarrow> miller_input H E R Q"
 unfolding presentation_def agrees_def miller_input_def
 apply (elim conjE)
 apply (erule list_all2_induct)
  apply simp
 by (auto simp:represents_def split:prod.splits intro:cp_env(1))

lemma represented_cv:
 assumes i:"inj j" and r:"represents j C E R L T t a"
 shows "parS (length L) (closeSub j E w) t \<simeq> inst (length L) w a"
proof -
 have p:"cp C E R L a T" "clean j a" "ctx L (sig j C E R) \<turnstile> t : T" "nf t=nf (codeD j (length L) a)"
   using r unfolding represents_def by blast+
 have "t \<simeq> codeD j (length L) a" using conversion_iff[OF p(3) code_type(1)[OF i p(1,2)]] p(4) by blast
 then show ?thesis by (rule cv_trans[OF par_cv code_beta(1)[OF i p(1,2)]])
qed
lemma cv_iff: "a \<simeq> c \<Longrightarrow> b \<simeq> d \<Longrightarrow> (a \<simeq> b \<longleftrightarrow> c \<simeq> d)"
 by (meson cv_square cv_sym)
lemma raw_eq:
 assumes i:"inj j" and l:"list_all2 (presents j C E R) S Q"
 shows "(\<forall>(L,T,a,b)\<in>set S. parS (length L) (closeSub j E w) a \<simeq> parS (length L) (closeSub j E w) b) \<longleftrightarrow>
        (\<forall>(L,T,a,b)\<in>set Q. inst (length L) w a \<simeq> inst (length L) w b)"
 using l
proof (induction rule:list_all2_induct)
 case (Cons x xs y ys)
 obtain L T a b where x:"x=(L,T,a,b)" by (cases x) auto
 obtain U B c d where y:"y=(U,B,c,d)" by (cases y) auto
 have h:"U=L" "B=T" "represents j C E R L T a c" "represents j C E R L T b d"
   using Cons.hyps(1) by (auto simp:x y)
 have r:"parS (length L) (closeSub j E w) a \<simeq> parS (length L) (closeSub j E w) b \<longleftrightarrow>
          inst (length L) w c \<simeq> inst (length L) w d"
   by (rule cv_iff[OF represented_cv[OF i h(3)] represented_cv[OF i h(4)]])
 show ?case by (simp only:x y h list.set ball_simps case_prod_conv r Cons.IH)
qed simp
lemma raw_close:
 assumes p:"presentation j C E R S Q" and w:"unifies H E R Q v"
 shows "rawSol j E R H S (closeSub j E v)"
proof -
 have i:"inj j" "list_all2 (presents j C E R) S Q" using p unfolding presentation_def by blast+
 show ?thesis unfolding rawSol_def raw_eq[OF i] using w unfolding unifies_def by (blast intro:closeSub_type[OF i(1)])
qed
lemma raw_open:
 assumes p:"presentation j C E R S Q" and w:"rawSol j E R H S s"
 shows "unifies H E R Q (openSub j E s)"
proof -
 have i:"inj j" "list_all2 (presents j C E R) S Q" using p unfolding presentation_def by blast+
 have t:"substitution j E R H s" using w unfolding rawSol_def by blast
 show ?thesis unfolding unifies_def raw_eq[OF i,symmetric]
   apply (intro conjI)
   apply (rule openSub_type[OF t])
   using w unfolding rawSol_def
   by (fast intro:cv_square[OF _ par_cong[OF reopen[OF i(1) t]] par_cong[OF reopen[OF i(1) t]]])
qed
end
