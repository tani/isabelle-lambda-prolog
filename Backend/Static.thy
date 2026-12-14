theory Static imports "LP_Types.Checks" begin

text \<open>Explicit binder types make checking syntax directed. Indices for
  template slots and locally bound variables belong to different contexts.\<close>
datatype expr = Global nat | Bound nat | Slot nat | Apply expr expr | Bind ty expr
type_synonym types = "ty list"
fun lookup :: "'a list \<Rightarrow> nat \<Rightarrow> 'a option" where
 "lookup [] i=None"
| "lookup (x#xs) 0=Some x"
| "lookup (x#xs) (Suc i)=lookup xs i"
lemma lookup_iff: "lookup xs i=Some x \<longleftrightarrow> i<length xs \<and> xs!i=x"
proof (induction xs arbitrary:i)
 case (Cons a l) then show ?case by (cases i) auto
qed simp
fun applyTy :: "ty option \<Rightarrow> ty option \<Rightarrow> ty option" where
 "applyTy (Some (Arr A B)) (Some T)=(if T=A then Some B else None)"
| "applyTy _ _=None"
lemma applyTy_iff: "applyTy f a=Some T \<longleftrightarrow> (\<exists>A. f=Some (Arr A T) \<and> a=Some A)"
 by (induction f a rule:applyTy.induct) auto
fun infer :: "env \<Rightarrow> types \<Rightarrow> types \<Rightarrow> expr \<Rightarrow> ty option" where
 "infer G E L (Global c)=Some (G c)"
| "infer G E L (Bound i)=lookup L i"
| "infer G E L (Slot i)=lookup E i"
| "infer G E L (Apply f a)=applyTy (infer G E L f) (infer G E L a)"
| "infer G E L (Bind A b)=map_option (Arr A) (infer G E (A#L) b)"

inductive typesOf :: "env \<Rightarrow> types \<Rightarrow> types \<Rightarrow> expr \<Rightarrow> ty \<Rightarrow> bool" for G E where
 symbol: "typesOf G E L (Global c) (G c)"
| bound: "i<length L \<Longrightarrow> typesOf G E L (Bound i) (L!i)"
| slot: "i<length E \<Longrightarrow> typesOf G E L (Slot i) (E!i)"
| app: "typesOf G E L f (Arr A B) \<Longrightarrow> typesOf G E L a A \<Longrightarrow> typesOf G E L (Apply f a) B"
| lam: "typesOf G E (A#L) b B \<Longrightarrow> typesOf G E L (Bind A b) (Arr A B)"
theorem infer_iff: "infer G E L t=Some T \<longleftrightarrow> typesOf G E L t T"
proof
 show "infer G E L t=Some T \<Longrightarrow> typesOf G E L t T"
  by (induction t arbitrary:L T) (auto simp:lookup_iff applyTy_iff intro:typesOf.intros split:option.splits,meson typesOf.app)
 show "typesOf G E L t T \<Longrightarrow> infer G E L t=Some T"
  by (induction rule:typesOf.induct) (auto simp:lookup_iff)
qed
fun eraseT :: "nat \<Rightarrow> expr \<Rightarrow> dB" where
 "eraseT n (Global c)=Var (n+c)"
| "eraseT n (Bound i)=Var i"
| "eraseT n (Slot i)=Var i"
| "eraseT n (Apply f a)=eraseT n f \<degree> eraseT n a"
| "eraseT n (Bind A b)=D (eraseT (Suc n) b)"
lemma checked_term:
 "typesOf G E L t T \<Longrightarrow> E=[] \<Longrightarrow> ctx L G \<turnstile> eraseT (length L) t : T"
 by (induction rule:typesOf.induct) (auto simp:ctx_cons ctx_bound)
abbreviation propT where "propT \<equiv> Atom 0"
definition rigidEnv :: "env \<Rightarrow> env" where "rigidEnv C p=C (2*p)"
datatype goal = Done | Eq ty expr expr | Both goal goal | Either goal goal
 | AllG ty goal | ExG ty goal | Local nat types expr goal goal | Call nat expr | Dyn expr
datatype clause = Rule nat types expr goal
type_synonym db = "clause list"
fun lead where
 "lead (Global p)=Some p" | "lead (Apply f a)=lead f" | "lead _=None"
inductive validG :: "env \<Rightarrow> types \<Rightarrow> goal \<Rightarrow> bool" for G where
 doneG: "validG G E Done"
| equ: "typesOf G E [] t T \<Longrightarrow> typesOf G E [] u T \<Longrightarrow> validG G E (Eq T t u)"
| andG: "validG G E a \<Longrightarrow> validG G E b \<Longrightarrow> validG G E (Both a b)"
| orG: "validG G E a \<Longrightarrow> validG G E b \<Longrightarrow> validG G E (Either a b)"
| allG: "validG G (A#E) a \<Longrightarrow> validG G E (AllG A a)"
| exG: "validG G (A#E) a \<Longrightarrow> validG G E (ExG A a)"
| impG: "lead h=Some p \<Longrightarrow> typesOf G (X@E) [] h propT \<Longrightarrow> validG G (X@E) b \<Longrightarrow> validG G E a \<Longrightarrow>
   validG G E (Local p X h b a)"
| callG: "lead t=Some p \<Longrightarrow> typesOf G E [] t propT \<Longrightarrow> validG G E (Call p t)"
| dynG: "typesOf G E [] t propT \<Longrightarrow> validG G E (Dyn t)"
fun checkG where
 "checkG G E Done=True"
| "checkG G E (Eq T t u)=(infer G E [] t=Some T \<and> infer G E [] u=Some T)"
| "checkG G E (Both a b)=(checkG G E a \<and> checkG G E b)"
| "checkG G E (Either a b)=(checkG G E a \<and> checkG G E b)"
| "checkG G E (AllG A a)=checkG G (A#E) a"
| "checkG G E (ExG A a)=checkG G (A#E) a"
| "checkG G E (Local p X h b a)=(lead h=Some p \<and> infer G (X@E) [] h=Some propT \<and> checkG G (X@E) b \<and> checkG G E a)"
| "checkG G E (Call p t)=(lead t=Some p \<and> infer G E [] t=Some propT)"
| "checkG G E (Dyn t)=(infer G E [] t=Some propT)"
lemma goal_iff: "checkG G E a \<longleftrightarrow> validG G E a"
proof
 show "checkG G E a \<Longrightarrow> validG G E a"
   by (induction a arbitrary:E) (auto simp:infer_iff split:option.splits intro:validG.intros dest:infer_iff[THEN iffD1])
 show "validG G E a \<Longrightarrow> checkG G E a"
   by (induction rule:validG.induct) (auto simp:infer_iff[symmetric])
qed
definition wellTyped where
 "wellTyped C P X g \<longleftrightarrow> validG (rigidEnv C) X g \<and>
  (\<forall>p E h b. Rule p E h b\<in>set P \<longrightarrow> lead h=Some p \<and> typesOf (rigidEnv C) E [] h propT \<and> validG (rigidEnv C) E b)"
fun checkRule where
 "checkRule G (Rule p E h b)=(lead h=Some p \<and> infer G E [] h=Some propT \<and> checkG G E b)"
definition typecheck where
 "typecheck C P X g \<longleftrightarrow> checkG (rigidEnv C) X g \<and> list_all (checkRule (rigidEnv C)) P"
theorem typecheck_iff: "typecheck C P X g \<longleftrightarrow> wellTyped C P X g"
 unfolding typecheck_def wellTyped_def list_all_iff
 apply (induction P)
  apply (simp add:goal_iff)
 subgoal for c P by (cases c) (auto simp:goal_iff infer_iff) done
end
