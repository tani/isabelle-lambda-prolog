import scala.collection.mutable
import scala.util.Using
import scala.io.Source
import LP.*

object Main {
  def n(i: Int): nat = Nat(BigInt(i))
  val zero = n(0)
  type Equation = (List[typea], (typea, (expr, expr)))
  type Answer = (List[typea], (List[Equation], (nat => List[typea], nat => dB)))
  def int(i: nat): Int = integer_of_nat(i).toInt
  val prop = Atom(zero)
  val data = Atom(n(1))
  private val lex = """%[^\n]*|[A-Za-z_][A-Za-z_0-9']*|[0-9]+|->|:-|=>|\?-|\S""".r
  private def word(x: String): Boolean = x.nonEmpty && (x.head.isLetterOrDigit || x.head == '_')

  final class Reader {
    private val symbols = mutable.LinkedHashMap.empty[String, Int]
    private val names = mutable.LinkedHashMap.empty[String, Int]
    private var tokens = Vector.empty[String]
    private var at = 0
    private var anon = 0
    private def reset(src: String): Unit = {
      tokens = lex.findAllIn(src).filterNot(_.startsWith("%")).toVector
      at = 0
      names.clear()
    }
    private def peek(k: Int = 0): String = tokens.lift(at + k).getOrElse("")
    private def accept(s: String): Boolean = {
      if (peek() != s) false else { at += 1; true }
    }
    private def error(msg: String): Nothing =
      throw new IllegalArgumentException(s"$msg at token $at near " + tokens.slice(at, at+7).mkString(" "))
    private def need(s: String): Unit = if (!accept(s)) error("expected " + s)
    private def ident(): String = {
      val x = peek()
      if (!word(x)) error("expected a name")
      at += 1
      x
    }
    private def constant(x: String): nat = n(symbols.getOrElseUpdate(x, symbols.size))
    private def ref(x: String, env: List[String], bound: List[String]): expr = {
      val b = bound.indexOf(x)
      val e = env.indexOf(x)
      if (b >= 0) Bound(n(b))
      else if (e >= 0) Slot(n(e))
      else if (x.head.isUpper || x.head == '_') {
        val y = if (x == "_") { anon += 1; "_#" + anon } else x
        Slot(n(env.size + names.getOrElseUpdate(y, names.size)))
      } else Global(constant(x))
    }
    private def term(env: List[String], bound: List[String] = Nil): expr = {
      def atom(): expr = {
        if (accept("(")) {
          val x = term(env, bound)
          need(")")
          x
        } else {
          val x = ident()
          if (accept("\\")) Bind(freshType(),term(env, x :: bound)) else ref(x, env, bound)
        }
      }
      var t = atom()
      while (word(peek()) || peek() == "(") t = Apply(t, atom())
      t
    }
    private def head(t: expr): (expr,List[expr]) = {
      @annotation.tailrec
      def loop(y: expr, xs: List[expr]): (expr,List[expr]) = y match {
        case Apply(f,x) => loop(f, x::xs)
        case _ => (y,xs)
      }
      loop(t, Nil)
    }
    private def clauseHead(t: expr): (nat,expr) = head(t) match {
      case (Global(p),xs) => (p,t)
      case _ => error("a clause needs a constant predicate")
    }
    private def afterGroup: String = {
      var depth = 0
      var k = 0
      while (k == 0 || depth > 0) {
        peek(k) match {
          case "(" => depth += 1
          case ")" => depth -= 1
          case "" => error("unclosed (")
          case _ => ()
        }
        k += 1
      }
      peek(k)
    }
    private def simple(env: List[String]): goal = {
      if (peek() == "pi" || peek() == "sigma") {
        val universal = accept("pi")
        if (!universal) need("sigma")
        val x = ident()
        need("\\")
        val g = disj(x :: env)
        if (universal) AllG(freshType(),g) else ExG(freshType(),g)
      } else if (accept("true")) Done()
      else if (peek() == "(" && afterGroup == "=>") {
        need("(")
        var fresh = List.empty[String]
        while (accept("pi")) { fresh = ident() :: fresh; need("\\") }
        val local = fresh ++ env
        val (p,h) = clauseHead(term(local))
        val b = if (accept(":-")) disj(local) else Done()
        need(")")
        need("=>")
        Local(p,vars(fresh.size),h,b,disj(env))
      } else if (peek() == "(" && Set("",")",",",";",".").contains(afterGroup)) {
        need("(")
        val g = disj(env)
        need(")")
        g
      } else {
        val t = term(env)
        if (accept("=")) Eq(freshType(),t, term(env))
        else if (accept("=>")) {
          val (p,h) = clauseHead(t)
          Local(p,Nil,h,Done(),disj(env))
        } else head(t) match {
          case (Global(p),xs) => Call(p,t)
          case _ => Dyn(t)
        }
      }
    }
    private def conj(env: List[String]): goal = {
      val g = simple(env)
      if (accept(",")) Both(g,conj(env)) else g
    }
    private def disj(env: List[String]): goal = {
      val g = conj(env)
      if (accept(";")) Either(g,disj(env)) else g
    }
    def program(src: String): List[clause] = {
      reset(src)
      val db = List.newBuilder[clause]
      while (peek() != "") {
        if (accept("type")) {
          val id = constant(ident())
          same(global(id),readType())
          need(".")
        } else {
          names.clear()
          val (p,h) = clauseHead(term(Nil))
          val b = if (accept(":-")) disj(Nil) else Done()
          need(".")
          db += Rule(p,vars(names.size),h,b)
        }
      }
      db.result()
    }
    def query(src: String): (List[typea],goal) = {
      reset(src)
      accept("?-")
      val g = disj(Nil)
      accept(".")
      if (peek() != "") error("trailing query tokens")
      (vars(names.size),g)
    }

    // Surface elaboration only. All annotations are checked again in HOL.
    private val sig = mutable.Map.empty[nat,typea]
    private val bases = mutable.Map[String,typea]("o" -> prop, "i" -> data)
    private val links = mutable.Map.empty[typea,typea]
    private var serial = 0
    private def freshType(): typea = { serial += 1; Atom(n(2*serial+1)) }
    private def vars(k: Int) = List.fill(k)(freshType())
    private def global(id: nat): typea = sig.getOrElseUpdate(id,freshType())
    private def readType(): typea = {
      val a = if (accept("(")) { val t = readType(); need(")"); t }
              else bases.getOrElseUpdate(ident(), Atom(n(2*bases.size)))
      if (accept("->")) Fun(a,readType()) else a
    }
    private def variable(t: typea): Boolean = t match {
      case Atom(i) => int(i) > 1 && int(i)%2 == 1
      case _ => false
    }
    private def deref(t: typea): typea = links.get(t) match {
      case None => t
      case Some(u) => val v = deref(u); links(t)=v; v
    }
    private def occurs(x: typea,t: typea): Boolean = deref(t) match {
      case Fun(a,b) => occurs(x,a) || occurs(x,b)
      case y => y == x
    }
    private def same(a: typea, b: typea): Unit = (deref(a),deref(b)) match {
      case (x,y) if x == y => ()
      case (x,y) if variable(x) =>
        require(!occurs(x,y),"type error (infinite simple type)")
        links(x)=y
      case (x,y) if variable(y) => same(y,x)
      case (Fun(x,y),Fun(u,v)) => same(x,u); same(y,v)
      case (x,y) => throw new IllegalArgumentException(s"type error (incompatible types $x and $y)")
    }
    private def close(t: typea): typea = deref(t) match {
      case Fun(a,b) => Fun(close(a),close(b))
      case x if variable(x) => data
      case x => x
    }
    private def termTy(t: expr, e: List[typea], b: List[typea] = Nil): typea = t match {
      case Global(p) => global(p)
      case Bound(i) => b(int(i))
      case Slot(i) => e(int(i))
      case Bind(a,u) => Fun(a,termTy(u,e,a::b))
      case Apply(f,x) =>
        val out = freshType()
        same(termTy(f,e,b), Fun(termTy(x,e,b),out))
        out
    }
    private def collect(g: goal,e: List[typea]): Unit = g match {
      case Done() => ()
      case Eq(t,a,b) => same(t,termTy(a,e)); same(t,termTy(b,e))
      case Either(a,b) => collect(a,e); collect(b,e)
      case Both(a,b) => collect(a,e); collect(b,e)
      case AllG(t,a) => collect(a,t::e)
      case ExG(t,a) => collect(a,t::e)
      case Local(_,x,h,b,a) => same(prop,termTy(h,x++e)); collect(b,x++e); collect(a,e)
      case Call(_,a) => same(prop,termTy(a,e))
      case Dyn(a) => same(prop,termTy(a,e))
    }
    private def tm(t: expr): expr = t match {
      case Bind(a,b) => Bind(close(a),tm(b))
      case Apply(a,b) => Apply(tm(a),tm(b))
      case _ => t
    }
    private def typed(g: goal): goal = g match {
      case Done() => g
      case Eq(t,a,b) => Eq(close(t),tm(a),tm(b))
      case Either(a,b) => Either(typed(a),typed(b))
      case Both(a,b) => Both(typed(a),typed(b))
      case AllG(t,a) => AllG(close(t),typed(a))
      case ExG(t,a) => ExG(close(t),typed(a))
      case Local(p,x,h,b,a) => Local(p,x.map(close),tm(h),typed(b),typed(a))
      case Call(p,a) => Call(p,tm(a))
      case Dyn(a) => Dyn(tm(a))
    }
    def elaborate(db: String,q: String): (nat => typea,List[clause],List[typea],goal) = {
      val rules = program(db)
      val (x,g) = query(q)
      rules.foreach { case Rule(_,e,h,b) => same(prop,termTy(h,e)); collect(b,e) }
      collect(g,x)
      val cs = symbols.valuesIterator.map(i => close(global(n(i)))).toVector
      val c = (i: nat) => cs.lift(int(i)/2).getOrElse(data)
      val p = rules.map { case Rule(k,e,h,b) => Rule(k,e.map(close),tm(h),typed(b)) }
      val result = (c,p,x.map(close),typed(g))
      require(typecheck(c,p,result._3,result._4),"HOL type checker rejected the input")
      result
    }
    def printer(xTypes: List[typea]): Answer => String = {
      val cs = symbols.keys.toVector
      val outputs = names.iterator.filterNot(_._1.startsWith("_#")).toList
      def pp(t: dB, bs: List[String]): String = t match {
        case Var(j) if int(j)<bs.length => bs(int(j))
        case Var(j) =>
          val i = int(j)-bs.length
          if (i%2 == 0) cs(i/2) else "_G" + i/2
        case Abs(x) =>
          var name = "x" + bs.length
          while (symbols.contains(name) || bs.contains(name)) name += "'"
          "(" + name + "\\ " + pp(x,name::bs) + ")"
        case App(_,_) =>
          def spine(f: dB, xs: List[dB]): List[dB] = f match {
            case App(l,r) => spine(l,r::xs)
            case _ => f::xs
          }
          spine(t,Nil).map(pp(_,bs)).mkString("("," ",")")
      }
      a => if (outputs.isEmpty) "yes" else {
        val terms = visible(xTypes,a._2._2._2).toVector
        outputs.map { case (x,i) => x + " = " + pp(terms(i),Nil) }.mkString(", ")
      }
    }

    // The diagnostic payload has already been checked by HOL. Decode its
    // global codes and de Bruijn indices using the same names as the query.
    def violation(eq: Equation): String = {
      val (local,(_, (lhs,rhs))) = eq
      val constants = symbols.keys.toVector
      val vars = names.keys.toVector
      def binder(i: Int): String = {
        var id = "x" + i
        while (symbols.contains(id)) id += "'"
        id
      }
      def pp(t: dB, depth: Int, argument: Boolean = false): String = t match {
        case Var(j) if int(j) < depth => binder(depth - 1 - int(j))
        case Var(j) =>
          val k = int(j) - depth
          if (k%2 == 0) constants(k/2)
          else vars.lift(k/2).filterNot(_.startsWith("_#")).getOrElse("_G" + k/2)
        case Abs(body) => "(" + binder(depth) + "\\ " + pp(body,depth+1) + ")"
        case App(f,x) =>
          val s = pp(f,depth) + " " + pp(x,depth,true)
          if (argument) "(" + s + ")" else s
      }
      def side(a: expr) = pp(normalize(eraseT(n(local.size),a)),local.size)
      val scope = local.indices.map(i => "pi " + binder(i) + "\\ ").mkString
      s"Miller pattern violation: $scope${side(lhs)} = ${side(rhs)}\n" +
        "  Each logic variable must be applied only to distinct bound variables."
    }
  }

  final case class Result(answers: List[String], errors: List[String], cutoff: Boolean) {
    def status: Int = if (errors.nonEmpty) 3 else if (cutoff) 4 else 0
  }
  final class MillerError(msg: String) extends IllegalArgumentException(msg)

  def run(mode: String, db: String, q: String, depth: Int = 128): Result = {
    require(depth >= 0, "negative depth")
    val reader = new Reader
    val (c,p,x,g) = reader.elaborate(db,q)
    lazy val a = reportNaive(n(depth),c,p,x,g)
    lazy val b = reportWam(n(depth),c,p,x,g)
    def view(ans: Answer) = {
      val (z,(pool,(k,m))) = ans
      (z,pool,z.indices.map(i => (k(n(i)),m(meta(n(i))))))
    }
    def comparable(entry: outcome[Answer]) = entry match {
      case Success(v) => Right(view(v))
      case Rejected(reason) => Left(reason)
    }
    val reports = mode match {
      case "both" => require(a.map(comparable)==b.map(comparable),"different reports"); b
      case "naive" => a
      case "wam" => b
      case _ => throw new IllegalArgumentException("expected naive, wam or both")
    }
    val answers = List.newBuilder[String]
    val errors = mutable.LinkedHashSet.empty[String]
    val pp = reader.printer(x)
    var cutoff = false
    reports.foreach {
      case Success(v) => answers += pp(v)
      case Rejected(LogicalFailure()) => ()
      case Rejected(IllTyped()) => throw new IllegalArgumentException("ill-typed constraint")
      case Rejected(PatternError(_,eq)) => errors += reader.violation(eq)
      case Rejected(DepthExceeded()) => cutoff = true
    }
    Result(answers.result(),errors.toList,cutoff)
  }

  def direct(query: String): String = {
    val r = new Reader
    val (c,_,x,g) = r.elaborate("",query)
    var z = x
    var pool = List.empty[Equation]
    def collectEq(a: goal, l: List[typea], e: List[bindingD]): Unit = a match {
      case Eq(t,b,d) =>
        pool = (l,(t,(render(n(l.size),e,b),render(n(l.size),e,d)))) :: pool
      case Both(b,d) => collectEq(b,l,e); collectEq(d,l,e)
      case AllG(t,b) => collectEq(b,t::l,Eigen(n(l.size))::e)
      case ExG(t,b) =>
        val f = alloc(z,l,List(t),e)
        z = extend(z,l,List(t))
        collectEq(b,l,f)
      case Done() => ()
      case _ => throw new IllegalArgumentException("--mgu expects simultaneous equations, pi or sigma")
    }
    collectEq(g,Nil,alloc(Nil,Nil,x,Nil))
    diagnose(c,z,pool) match {
      case Success(v) => r.printer(x)((z,(pool,v)))
      case Rejected(LogicalFailure()) => "no unifier"
      case Rejected(PatternError(_,eq)) => throw new MillerError(r.violation(eq))
      case Rejected(IllTyped()) => throw new IllegalArgumentException("ill-typed constraint")
      case Rejected(DepthExceeded()) => sys.error("unexpected cutoff in simultaneous unification")
    }
  }
  def main(args: Array[String]): Unit = try {
    if (args.isEmpty || args.contains("--help")) {
      println("lp [naive|wam|both] file.lp ('query' | --batch) [depth=128]")
      println("lp --mgu 'equations' | --test")
      println("exit 2: input/type error, 3: Miller pattern violation, 4: depth exceeded")
    } else if (args.length == 2 && args(0) == "--mgu") println(direct(args(1)))
    else {
      require(args.length==3 || args.length==4,"see --help")
      require(args(1)!="-" || args(2)!="--batch","batch mode requires a program file")
      val db = if (args(1)=="-") Source.stdin.mkString
               else Using.resource(Source.fromFile(args(1),"UTF-8"))(_.mkString)
      val depth = args.lift(3).map(_.toInt).getOrElse(128)
      var status = 0
      def execute(q: String): Unit = {
        val result = run(args(0),db,q,depth)
        result.answers.foreach(println)
        if (result.answers.isEmpty && result.status==0) println("no answer")
        result.errors.foreach(msg => System.err.println("Error: " + msg))
        if (result.cutoff) System.err.println(s"Search depth exceeded ($depth)")
        // A later successful query or cutoff must not mask an earlier violation.
        if (status != 3 && result.status != 0) status = result.status
      }
      if (args(2)=="--batch") {
        Source.stdin.getLines().map(_.trim).filter(q => q.nonEmpty && !q.startsWith("%")).foreach { q =>
          println("?- " + q)
          execute(q)
        }
      } else execute(args(2))
      if (status!=0) sys.exit(status)
    }
  } catch {
    case e: MillerError => System.err.println("Error: " + e.getMessage); sys.exit(3)
    case e: IllegalArgumentException => System.err.println(e.getMessage); sys.exit(2)
    case e: java.io.IOException => System.err.println(e.getMessage); sys.exit(2)
  }
}
