import scala.io.Source
import scala.util.Using

object Tests {
  def main(args: Array[String]): Unit = {
    def example(name: String) = Using.resource(Source.fromFile("examples/"+name+".lp"))(_.mkString)
    val ho = example("hoas")
    val fam = example("family")
    var count = 0
    // Preserve sharing within each solution while abstracting from allocation order.
    def rename(line: String): String = line.split(" \\| ", -1).map { answer =>
      val vars = scala.collection.mutable.LinkedHashMap.empty[String,Int]
      "_G[0-9]+".r.replaceAllIn(answer, m => "_R" + vars.getOrElseUpdate(m.matched,vars.size))
    }.mkString(" | ")
    var failures = 0
    def test(db: String,q: String,expect: String,depth: Int = 48): Unit = {
      val printed = Main.run("both",db,q,depth).mkString(" | ")
      if (rename(printed) != rename(expect)) {
        failures += 1
        println(s"$q [$printed] expected [$expect]")
      }
      count += 1
    }
    def ill(db: String, q: String): Unit = {
      try { Main.run("both",db,q); sys.error("expected a type error for " + q) }
      catch { case e: IllegalArgumentException => require(e.getMessage.contains("type error")) }
      count += 1
    }
    test(fam,"ancestor alice X.","X = bob | X = clara | X = dana")
    test(fam,"parent bob X.","X = dana")
    test(fam,"parent X dana.","X = bob")
    test(fam,"parent nobody X.","")
    test(fam,"(pi z\\ parent z local) => parent bob X.","X = local | X = dana")
    test(fam,"(pi x\\ child x :- parent alice x) => child X.","X = bob | X = clara")
    test("a. a.","a.","yes | yes")
    test("p :- p. p.","p.","yes | yes",4)
    test("p :- p.","p.","",20)
    test("","true.","",1)
    test("","true.","yes",2)
    test("","(X = a ; X = b), X = b.","X = b")
    test("","X = f X.","")
    test("","pi x\\ X = x.","")
    test("","pi x\\ sigma y\\ y = x.","yes")
    test("","sigma y\\ pi x\\ y = x.","")
    test("","pi x\\ p x => p x.","yes")
    test("","(p => p), p.","")
    test("","pi x\\ pi y\\ x = y.","")
    test("","pi x\\ F x = f x x.","F = (x0\\ (f x0 x0))")
    test("","pi x\\ pi y\\ F x y = pair y x.","F = (x0\\ (x1\\ (pair x1 x0)))")
    test("","pi x\\ pi y\\ F x = G y.","F = (x0\\ _G1), G = (x0\\ _G1)")
    test("","pi x\\ pi y\\ F x y = F y x.","F = (x0\\ (x1\\ _G1))")
    test("","pi x\\ sigma y\\ X = f y, y = x.","")
    test("","(x\\ f x) = f.","yes")
    test("","(x\\ (y\\ z\\ y) x) = (a\\ b\\ a).","yes")
    test("","(x\\ x) = (y\\ a).","")
    test(ho,"of (lam (x\\ x)) T.","T = (arr _G4 _G4)")
    test(ho,"of (lam (x\\ lam (y\\ x))) T.","T = (arr _G4 (arr _G7 _G4))")
    test(ho,"of (lam (f\\ lam (x\\ app f x))) T.","T = (arr (arr _G7 _G9) (arr _G7 _G9))")
    test(ho,"cbn (app (lam (x\\ x)) (lam (x\\ x))) M.","M = (lam (x0\\ x0))")
    test(fam,"P = parent, P bob X.","P = parent, X = dana")
    test(fam,"P = (x\\ parent x), P bob dana.","P = parent")
    test("","pi x\\ pi y\\ F x = y.","")
    test("","pi x\\ pi y\\ F x = G y, G y = x.","")
    test("","pi x\\ pi y\\ F x y = F y x, F x y = x.","")
    test("","pi x\\ pi y\\ F x y = G y x, G y x = x, F y x = y.","F = (x0\\ (x1\\ x0)), G = (x0\\ (x1\\ x1))")
    test("","pi x\\ sigma y\\ X = f y, y = a.","X = (f a)")
    test("","pi x\\ pi y\\ F x = (z\\ pair x z).","F = pair")
    test("","pi x\\ (pi y\\ p y x) => p a x.","yes")
    test(example("typed"), "apply child bob X.", "X = alice")
    test("", "pi f\\ F (u\\ f u) = f a.", "F = (x0\\ (x0 a))")
    test("", "pi a\\ sigma x\\ (p x => p a).", "yes")
    test("", "pi a\\ sigma x\\ pi b\\ x = b.", "")
    ill(fam,"parent alice.")
    ill("","(x\\ x x) (x\\ x x) = a.")
    ill("type p i -> o. type a other. p a.", "true.")
    test("type p i -> o. type a i. p a.", "p X.", "X = a")
    test("", "F a = b.", "")
    test("", "F = (x\\ f x), F a = f a.", "F = f")
    test("", "pi x\\ F x x = f x.", "")
    require(Main.direct("F a = b.")=="outside Miller fragment")
    require(Main.direct("a = b.")=="no unifier")
    require(Main.direct("pi x\\ F x = x.")=="F = (x0\\ x0)")
    val c = (_: LP.nat) => Main.prop
    val g = LP.Eq(Main.data,LP.Global(Main.zero),LP.Global(Main.zero))
    require(!LP.typecheck(c,Nil,Nil,g))
    require(LP.executeNaive(Main.n(10),c,Nil,Nil,g).isEmpty)
    require(LP.executeWam(Main.n(10),c,Nil,Nil,g).isEmpty)
    require(LP.backend(c,Nil,List((Nil,(Main.data,(LP.Global(Main.zero),LP.Global(Main.zero))))))==LP.TypeError())
    require(failures==0,s"$failures failed")
    println(s"$count query tests and 7 direct checks passed")
  }
}
