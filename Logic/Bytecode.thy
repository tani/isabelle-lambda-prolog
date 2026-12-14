theory Bytecode imports Index begin
datatype put = PutConst nat | PutBound nat | PutSlot nat nat | MakeApp | MakeLam ty
fun emit where
 "emit k (Global p) c=PutConst (2*p)#c"
| "emit k (Bound i) c=PutBound i#c"
| "emit k (Slot i) c=PutSlot k i#c"
| "emit k (Apply a b) c=emit k a (emit k b (MakeApp#c))"
| "emit k (Bind A b) c=emit (Suc k) b (MakeLam A#c)"
fun load :: "frameEnv \<Rightarrow> nat \<Rightarrow> put list \<Rightarrow> expr list \<Rightarrow> expr list" where
 "load e n [] s=s"
| "load e n (PutConst p#c) s=load e n c (Global p#s)"
| "load e n (PutBound i#c) s=load e n c (Bound i#s)"
| "load e n (PutSlot k i#c) s=load e n c (readSlot (k+n) e i#s)"
| "load e n (MakeApp#c) (b#a#s)=load e n c (Apply a b#s)"
| "load e n (MakeLam A#c) (b#s)=load e n c (Bind A b#s)"
| "load e n _ _=[]"
definition pack where "pack t=emit 0 t []"
definition arg :: "types \<Rightarrow> frameEnv \<Rightarrow> put list \<Rightarrow> expr" where
 "arg L e c=(case load e (length L) c [] of [a] \<Rightarrow> a | _ \<Rightarrow> Slot 0)"
lemma emits:
 "load e n (emit k t c) s=load e n c (render (k+n) e t#s)"
 by (induction t arbitrary:k c s) auto
lemma argument[simp]: "arg L e (pack t)=atL L e t" by (simp add:arg_def pack_def emits)
datatype opn = Proceed | Unify ty "put list" "put list" | Seq opn opn | TryElse opn opn
 | NewName ty opn | NewVar ty opn | Augment nat types "put list" opn opn
 | Execute nat "put list" | MetaCall "put list"
fun compile where
 "compile Done=Proceed"
| "compile (Eq T a b)=Unify T (pack a) (pack b)"
| "compile (Both a b)=Seq (compile a) (compile b)"
| "compile (Either a b)=TryElse (compile a) (compile b)"
| "compile (AllG A a)=NewName A (compile a)"
| "compile (ExG A a)=NewVar A (compile a)"
| "compile (Local p X h b a)=Augment p X (pack h) (compile b) (compile a)"
| "compile (Call p a)=Execute p (pack a)"
| "compile (Dyn a)=MetaCall (pack a)"
datatype block = Allocate types "put list" opn frameEnv
type_synonym imageT = "block indexT \<times> block list"
type_synonym vm = "(imageT,opn) config"
fun assemble where "assemble (Cl p X h b z)=Allocate X (pack h) (compile b) z"
definition insertB where "insertB p b d=(pushT (path p) b (fst d),b#snd d)"
fun link where
 "link []=(Tip,[])"
| "link (c#cs)=insertB (predOf c) (assemble c) (link cs)"
lemma fetch[simp]: "lookupT (fst (link d)) (path p)=map assemble (filter (\<lambda>c. predOf c=p) d)"
 by (induction d) (auto simp:insertB_def)
lemma all_blocks[simp]: "snd (link d)=map assemble d"
 by (induction d) (auto simp:insertB_def)
fun encF where "encF (F d L e a)=F (link d) L e (compile a)"
fun enc where "enc (St Z Q gs)=St Z Q (map encF gs)"
end
