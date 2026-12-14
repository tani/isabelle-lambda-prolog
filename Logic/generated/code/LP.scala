import scala.language.unsafeNulls

object LP {

abstract sealed class nat
final case class Nat(a : BigInt) extends nat

def integer_of_nat(x0 : nat) : BigInt = x0 match {
  case Nat(x) => x
}

def equal_nata(m : nat, n : nat) : Boolean =
  integer_of_nat(m) == integer_of_nat(n)

trait equal[A] {
  val `LP.equal` : (A, A) => Boolean
}
def equal[A](a : A, b : A)(implicit A: equal[A]) : Boolean = A.`LP.equal`(a, b)
object equal {
  implicit def `LP.equal_type` : equal[typea] = new equal[typea] {
    val `LP.equal` = (a : typea, b : typea) => equal_typea(a, b)
  }
  implicit def `LP.equal_nat` : equal[nat] = new equal[nat] {
    val `LP.equal` = (a : nat, b : nat) => equal_nata(a, b)
  }
}

def times_nata(m : nat, n : nat) : nat =
  Nat(integer_of_nat(m) * integer_of_nat(n))

trait times[A] {
  val `LP.times` : (A, A) => A
}
def times[A](a : A, b : A)(implicit A: times[A]) : A = A.`LP.times`(a, b)
object times {
  implicit def `LP.times_nat` : times[nat] = new times[nat] {
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait dvd[A] extends times[A] {
}
object dvd {
  implicit def `LP.dvd_nat` : dvd[nat] = new dvd[nat] {
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

abstract sealed class num
final case class One() extends num
final case class Bit0(a : num) extends num
final case class Bit1(a : num) extends num

def one_nata : nat = Nat(BigInt(1))

trait one[A] {
  val `LP.one` : A
}
def one[A](implicit A: one[A]) : A = A.`LP.one`
object one {
  implicit def `LP.one_nat` : one[nat] = new one[nat] {
    val `LP.one` = one_nata
  }
}

def plus_nata(m : nat, n : nat) : nat =
  Nat(integer_of_nat(m) + integer_of_nat(n))

trait plus[A] {
  val `LP.plus` : (A, A) => A
}
def plus[A](a : A, b : A)(implicit A: plus[A]) : A = A.`LP.plus`(a, b)
object plus {
  implicit def `LP.plus_nat` : plus[nat] = new plus[nat] {
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

def zero_nata : nat = Nat(BigInt(0))

trait zero[A] {
  val `LP.zero` : A
}
def zero[A](implicit A: zero[A]) : A = A.`LP.zero`
object zero {
  implicit def `LP.zero_nat` : zero[nat] = new zero[nat] {
    val `LP.zero` = zero_nata
  }
}

trait semigroup_add[A] extends plus[A] {
}
object semigroup_add {
  implicit def `LP.semigroup_add_nat` : semigroup_add[nat] = new
    semigroup_add[nat] {
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait numeral[A] extends one[A] with semigroup_add[A] {
}
object numeral {
  implicit def `LP.numeral_nat` : numeral[nat] = new numeral[nat] {
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
    val `LP.one` = one_nata
  }
}

trait power[A] extends one[A] with times[A] {
}
object power {
  implicit def `LP.power_nat` : power[nat] = new power[nat] {
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.one` = one_nata
  }
}

trait ord[A] {
  val `LP.less_eq` : (A, A) => Boolean
  val `LP.less` : (A, A) => Boolean
}
def less_eq[A](a : A, b : A)(implicit A: ord[A]) : Boolean =
  A.`LP.less_eq`(a, b)
def less[A](a : A, b : A)(implicit A: ord[A]) : Boolean = A.`LP.less`(a, b)
object ord {
  implicit def `LP.ord_integer` : ord[BigInt] = new ord[BigInt] {
    val `LP.less_eq` = (a : BigInt, b : BigInt) => a <= b
    val `LP.less` = (a : BigInt, b : BigInt) => a < b
  }
}

def max[A : ord](a : A, b : A) : A =
  (less_eq[A](a, b) match { case true => b case false => a })

def minus_nata(m : nat, n : nat) : nat =
  Nat(max[BigInt](BigInt(0), integer_of_nat(m) - integer_of_nat(n)))

trait minus[A] {
  val `LP.minus` : (A, A) => A
}
def minus[A](a : A, b : A)(implicit A: minus[A]) : A = A.`LP.minus`(a, b)
object minus {
  implicit def `LP.minus_nat` : minus[nat] = new minus[nat] {
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
  }
}

def apsnd[A, B, C](f : A => B, x1 : (C, A)) : (C, B) = (f, x1) match {
  case (f, (x, y)) => (x, f(y))
}

def divmod_integer(k : BigInt, l : BigInt) : (BigInt, BigInt) =
  (k == BigInt(0) match { case true => (BigInt(0), BigInt(0))
    case false => (BigInt(0) < l match {
                    case true => (BigInt(0) < k match {
                                   case true => ((k: BigInt) => (l: BigInt) =>
          l == 0 match { case true => (BigInt(0), k) case false => (k.abs /% l.abs) }).apply(k).apply(l)
                                   case false => {
           val (r, s) =
             ((k: BigInt) => (l: BigInt) =>
               l == 0 match { case true => (BigInt(0), k) case false => (k.abs /% l.abs) }).apply(k).apply(l) : ((BigInt,
                                  BigInt));
           (s == BigInt(0) match { case true => ((- r), BigInt(0))
             case false => ((- r) - BigInt(1), l - s) })
         }
                                   })
                    case false => (l == BigInt(0) match {
                                    case true => (BigInt(0), k)
                                    case false => apsnd[BigInt, BigInt,
                 BigInt](((a : BigInt) => (- a)),
                          (k < BigInt(0) match {
                            case true => ((k: BigInt) => (l: BigInt) =>
   l == 0 match { case true => (BigInt(0), k) case false => (k.abs /% l.abs) }).apply(k).apply(l)
                            case false => {
    val (r, s) =
      ((k: BigInt) => (l: BigInt) =>
        l == 0 match { case true => (BigInt(0), k) case false => (k.abs /% l.abs) }).apply(k).apply(l) : ((BigInt,
                           BigInt));
    (s == BigInt(0) match { case true => ((- r), BigInt(0))
      case false => ((- r) - BigInt(1), (- l) - s) })
  }
                            }))
                                    })
                    })
    })

def fst[A, B](x0 : (A, B)) : A = x0 match {
  case (x1, x2) => x1
}

def divide_integer(k : BigInt, l : BigInt) : BigInt =
  fst[BigInt, BigInt](divmod_integer(k, l))

def divide_nata(m : nat, n : nat) : nat =
  Nat(divide_integer(integer_of_nat(m), integer_of_nat(n)))

trait divide[A] {
  val `LP.divide` : (A, A) => A
}
def divide[A](a : A, b : A)(implicit A: divide[A]) : A = A.`LP.divide`(a, b)
object divide {
  implicit def `LP.divide_nat` : divide[nat] = new divide[nat] {
    val `LP.divide` = (a : nat, b : nat) => divide_nata(a, b)
  }
}

def snd[A, B](x0 : (A, B)) : B = x0 match {
  case (x1, x2) => x2
}

def modulo_integer(k : BigInt, l : BigInt) : BigInt =
  snd[BigInt, BigInt](divmod_integer(k, l))

def modulo_nata(m : nat, n : nat) : nat =
  Nat(modulo_integer(integer_of_nat(m), integer_of_nat(n)))

trait modulo[A] extends divide[A] with dvd[A] {
  val `LP.modulo` : (A, A) => A
}
def modulo[A](a : A, b : A)(implicit A: modulo[A]) : A = A.`LP.modulo`(a, b)
object modulo {
  implicit def `LP.modulo_nat` : modulo[nat] = new modulo[nat] {
    val `LP.modulo` = (a : nat, b : nat) => modulo_nata(a, b)
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.divide` = (a : nat, b : nat) => divide_nata(a, b)
  }
}

trait ab_semigroup_add[A] extends semigroup_add[A] {
}
object ab_semigroup_add {
  implicit def `LP.ab_semigroup_add_nat` : ab_semigroup_add[nat] = new
    ab_semigroup_add[nat] {
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait monoid_add[A] extends semigroup_add[A] with zero[A] {
}
object monoid_add {
  implicit def `LP.monoid_add_nat` : monoid_add[nat] = new monoid_add[nat] {
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait comm_monoid_add[A] extends ab_semigroup_add[A] with monoid_add[A] {
}
object comm_monoid_add {
  implicit def `LP.comm_monoid_add_nat` : comm_monoid_add[nat] = new
    comm_monoid_add[nat] {
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait mult_zero[A] extends times[A] with zero[A] {
}
object mult_zero {
  implicit def `LP.mult_zero_nat` : mult_zero[nat] = new mult_zero[nat] {
    val `LP.zero` = zero_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait semigroup_mult[A] extends times[A] {
}
object semigroup_mult {
  implicit def `LP.semigroup_mult_nat` : semigroup_mult[nat] = new
    semigroup_mult[nat] {
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait semiring[A] extends ab_semigroup_add[A] with semigroup_mult[A] {
}
object semiring {
  implicit def `LP.semiring_nat` : semiring[nat] = new semiring[nat] {
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait semiring_0[A]
  extends comm_monoid_add[A] with mult_zero[A] with semiring[A] {
}
object semiring_0 {
  implicit def `LP.semiring_0_nat` : semiring_0[nat] = new semiring_0[nat] {
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait semiring_no_zero_divisors[A] extends semiring_0[A] {
}
object semiring_no_zero_divisors {
  implicit def
    `LP.semiring_no_zero_divisors_nat` : semiring_no_zero_divisors[nat] = new
    semiring_no_zero_divisors[nat] {
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait monoid_mult[A] extends semigroup_mult[A] with power[A] {
}
object monoid_mult {
  implicit def `LP.monoid_mult_nat` : monoid_mult[nat] = new monoid_mult[nat] {
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait semiring_numeral[A]
  extends monoid_mult[A] with numeral[A] with semiring[A] {
}
object semiring_numeral {
  implicit def `LP.semiring_numeral_nat` : semiring_numeral[nat] = new
    semiring_numeral[nat] {
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait zero_neq_one[A] extends one[A] with zero[A] {
}
object zero_neq_one {
  implicit def `LP.zero_neq_one_nat` : zero_neq_one[nat] = new zero_neq_one[nat]
    {
    val `LP.zero` = zero_nata
    val `LP.one` = one_nata
  }
}

trait semiring_1[A]
  extends semiring_numeral[A] with semiring_0[A] with zero_neq_one[A] {
}
object semiring_1 {
  implicit def `LP.semiring_1_nat` : semiring_1[nat] = new semiring_1[nat] {
    val `LP.zero` = zero_nata
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait semiring_1_no_zero_divisors[A]
  extends semiring_1[A] with semiring_no_zero_divisors[A] {
}
object semiring_1_no_zero_divisors {
  implicit def
    `LP.semiring_1_no_zero_divisors_nat` : semiring_1_no_zero_divisors[nat] =
    new semiring_1_no_zero_divisors[nat] {
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait cancel_semigroup_add[A] extends semigroup_add[A] {
}
object cancel_semigroup_add {
  implicit def `LP.cancel_semigroup_add_nat` : cancel_semigroup_add[nat] = new
    cancel_semigroup_add[nat] {
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait cancel_ab_semigroup_add[A]
  extends ab_semigroup_add[A] with cancel_semigroup_add[A] with minus[A] {
}
object cancel_ab_semigroup_add {
  implicit def `LP.cancel_ab_semigroup_add_nat` : cancel_ab_semigroup_add[nat] =
    new cancel_ab_semigroup_add[nat] {
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait cancel_comm_monoid_add[A]
  extends cancel_ab_semigroup_add[A] with comm_monoid_add[A] {
}
object cancel_comm_monoid_add {
  implicit def `LP.cancel_comm_monoid_add_nat` : cancel_comm_monoid_add[nat] =
    new cancel_comm_monoid_add[nat] {
    val `LP.zero` = zero_nata
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait semiring_0_cancel[A] extends cancel_comm_monoid_add[A] with semiring_0[A]
  {
}
object semiring_0_cancel {
  implicit def `LP.semiring_0_cancel_nat` : semiring_0_cancel[nat] = new
    semiring_0_cancel[nat] {
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait ab_semigroup_mult[A] extends semigroup_mult[A] {
}
object ab_semigroup_mult {
  implicit def `LP.ab_semigroup_mult_nat` : ab_semigroup_mult[nat] = new
    ab_semigroup_mult[nat] {
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait comm_semiring[A] extends ab_semigroup_mult[A] with semiring[A] {
}
object comm_semiring {
  implicit def `LP.comm_semiring_nat` : comm_semiring[nat] = new
    comm_semiring[nat] {
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait comm_semiring_0[A] extends comm_semiring[A] with semiring_0[A] {
}
object comm_semiring_0 {
  implicit def `LP.comm_semiring_0_nat` : comm_semiring_0[nat] = new
    comm_semiring_0[nat] {
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait comm_semiring_0_cancel[A]
  extends comm_semiring_0[A] with semiring_0_cancel[A] {
}
object comm_semiring_0_cancel {
  implicit def `LP.comm_semiring_0_cancel_nat` : comm_semiring_0_cancel[nat] =
    new comm_semiring_0_cancel[nat] {
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait semiring_1_cancel[A] extends semiring_0_cancel[A] with semiring_1[A] {
}
object semiring_1_cancel {
  implicit def `LP.semiring_1_cancel_nat` : semiring_1_cancel[nat] = new
    semiring_1_cancel[nat] {
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait comm_monoid_mult[A]
  extends ab_semigroup_mult[A] with monoid_mult[A] with dvd[A] {
}
object comm_monoid_mult {
  implicit def `LP.comm_monoid_mult_nat` : comm_monoid_mult[nat] = new
    comm_monoid_mult[nat] {
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait comm_semiring_1[A]
  extends comm_monoid_mult[A] with comm_semiring_0[A] with semiring_1[A] {
}
object comm_semiring_1 {
  implicit def `LP.comm_semiring_1_nat` : comm_semiring_1[nat] = new
    comm_semiring_1[nat] {
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
  }
}

trait comm_semiring_1_cancel[A]
  extends comm_semiring_0_cancel[A] with comm_semiring_1[A] with
    semiring_1_cancel[A]
  {
}
object comm_semiring_1_cancel {
  implicit def `LP.comm_semiring_1_cancel_nat` : comm_semiring_1_cancel[nat] =
    new comm_semiring_1_cancel[nat] {
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait semidom[A]
  extends comm_semiring_1_cancel[A] with semiring_1_no_zero_divisors[A] {
}
object semidom {
  implicit def `LP.semidom_nat` : semidom[nat] = new semidom[nat] {
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait divide_trivial[A] extends one[A] with zero[A] with divide[A] {
}
object divide_trivial {
  implicit def `LP.divide_trivial_nat` : divide_trivial[nat] = new
    divide_trivial[nat] {
    val `LP.divide` = (a : nat, b : nat) => divide_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.one` = one_nata
  }
}

trait semiring_no_zero_divisors_cancel[A] extends semiring_no_zero_divisors[A] {
}
object semiring_no_zero_divisors_cancel {
  implicit def
    `LP.semiring_no_zero_divisors_cancel_nat` : semiring_no_zero_divisors_cancel[nat]
    = new semiring_no_zero_divisors_cancel[nat] {
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait semidom_divide[A]
  extends divide_trivial[A] with semidom[A] with
    semiring_no_zero_divisors_cancel[A]
  {
}
object semidom_divide {
  implicit def `LP.semidom_divide_nat` : semidom_divide[nat] = new
    semidom_divide[nat] {
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
    val `LP.one` = one_nata
    val `LP.zero` = zero_nata
    val `LP.divide` = (a : nat, b : nat) => divide_nata(a, b)
  }
}

trait semiring_modulo[A] extends comm_semiring_1_cancel[A] with modulo[A] {
}
object semiring_modulo {
  implicit def `LP.semiring_modulo_nat` : semiring_modulo[nat] = new
    semiring_modulo[nat] {
    val `LP.modulo` = (a : nat, b : nat) => modulo_nata(a, b)
    val `LP.divide` = (a : nat, b : nat) => divide_nata(a, b)
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait semiring_modulo_trivial[A]
  extends divide_trivial[A] with semiring_modulo[A] {
}
object semiring_modulo_trivial {
  implicit def `LP.semiring_modulo_trivial_nat` : semiring_modulo_trivial[nat] =
    new semiring_modulo_trivial[nat] {
    val `LP.modulo` = (a : nat, b : nat) => modulo_nata(a, b)
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
    val `LP.one` = one_nata
    val `LP.zero` = zero_nata
    val `LP.divide` = (a : nat, b : nat) => divide_nata(a, b)
  }
}

trait algebraic_semidom[A] extends semidom_divide[A] {
}
object algebraic_semidom {
  implicit def `LP.algebraic_semidom_nat` : algebraic_semidom[nat] = new
    algebraic_semidom[nat] {
    val `LP.divide` = (a : nat, b : nat) => divide_nata(a, b)
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

trait semidom_modulo[A]
  extends algebraic_semidom[A] with semiring_modulo_trivial[A] {
}
object semidom_modulo {
  implicit def `LP.semidom_modulo_nat` : semidom_modulo[nat] = new
    semidom_modulo[nat] {
    val `LP.modulo` = (a : nat, b : nat) => modulo_nata(a, b)
    val `LP.divide` = (a : nat, b : nat) => divide_nata(a, b)
    val `LP.minus` = (a : nat, b : nat) => minus_nata(a, b)
    val `LP.one` = one_nata
    val `LP.times` = (a : nat, b : nat) => times_nata(a, b)
    val `LP.zero` = zero_nata
    val `LP.plus` = (a : nat, b : nat) => plus_nata(a, b)
  }
}

abstract sealed class typea
final case class Atom(a : nat) extends typea
final case class Fun(a : typea, b : typea) extends typea

def equal_typea(x0 : typea, x1 : typea) : Boolean = (x0, x1) match {
  case (Atom(x1), Fun(x21, x22)) => false
  case (Fun(x21, x22), Atom(x1)) => false
  case (Fun(x21, x22), Fun(y21, y22)) =>
    equal_typea(x21, y21) && equal_typea(x22, y22)
  case (Atom(x1), Atom(y1)) => equal_nata(x1, y1)
}

abstract sealed class set[A]
final case class seta[A](a : List[A]) extends set[A]
final case class coset[A](a : List[A]) extends set[A]

abstract sealed class dB
final case class Var(a : nat) extends dB
final case class App(a : dB, b : dB) extends dB
final case class Abs(a : dB) extends dB

abstract sealed class permu
final case class IdP() extends permu
final case class Sw(a : nat, b : nat) extends permu
final case class SeqP(a : permu, b : permu) extends permu
final case class Up(a : permu) extends permu

abstract sealed class pat
final case class Con(a : nat) extends pat
final case class Ind(a : nat) extends pat
final case class Appa(a : pat, b : pat) extends pat
final case class Absa(a : pat) extends pat
final case class Hole(a : nat, b : permu) extends pat

abstract sealed class plan
final case class Reject() extends plan
final case class Pass(a : List[(pat, pat)]) extends plan
final case class Same(a : nat, b : permu, c : permu) extends plan
final case class Assign(a : nat, b : pat) extends plan

abstract sealed class expr
final case class Global(a : nat) extends expr
final case class Bound(a : nat) extends expr
final case class Slot(a : nat) extends expr
final case class Apply(a : expr, b : expr) extends expr
final case class Bind(a : typea, b : expr) extends expr

abstract sealed class goal
final case class Done() extends goal
final case class Eq(a : typea, b : expr, c : expr) extends goal
final case class Both(a : goal, b : goal) extends goal
final case class Either(a : goal, b : goal) extends goal
final case class AllG(a : typea, b : goal) extends goal
final case class ExG(a : typea, b : goal) extends goal
final case class Local(a : nat, b : List[typea], c : expr, d : goal, e : goal)
  extends goal
final case class Call(a : nat, b : expr) extends goal
final case class Dyn(a : expr) extends goal

abstract sealed class put
final case class PutConst(a : nat) extends put
final case class PutBound(a : nat) extends put
final case class PutSlot(a : nat, b : nat) extends put
final case class MakeApp() extends put
final case class MakeLam(a : typea) extends put

abstract sealed class opn
final case class Proceed() extends opn
final case class Unify(a : typea, b : List[put], c : List[put]) extends opn
final case class Seq(a : opn, b : opn) extends opn
final case class TryElse(a : opn, b : opn) extends opn
final case class NewName(a : typea, b : opn) extends opn
final case class NewVar(a : typea, b : opn) extends opn
final case class Augment(a : nat, b : List[typea], c : List[put], d : opn,
                          e : opn)
  extends opn
final case class Execute(a : nat, b : List[put]) extends opn
final case class MetaCall(a : List[put]) extends opn

abstract sealed class indexT[A]
final case class Tip[A]() extends indexT[A]
final case class Bin[A](a : indexT[A], b : List[A], c : indexT[A]) extends
  indexT[A]

abstract sealed class obj
final case class Co(a : nat) extends obj
final case class Ix(a : nat) extends obj
final case class Ap(a : obj, b : obj) extends obj
final case class Lam(a : obj) extends obj
final case class Par(a : nat, b : List[nat]) extends obj

abstract sealed class answer
final case class No() extends answer
final case class Yes(a : List[(nat, pat)], b : nat => nat => Boolean) extends
  answer

abstract sealed class clause
final case class Rule(a : nat, b : List[typea], c : expr, d : goal) extends
  clause

abstract sealed class verdict
final case class TypeError() extends verdict
final case class NonPattern() extends verdict
final case class NoSolution() extends verdict
final case class YesMGU(a : (nat => List[typea], nat => dB)) extends verdict

abstract sealed class bindingD
final case class Eigen(a : nat) extends bindingD
final case class Logic(a : nat, b : nat) extends bindingD

abstract sealed class block
final case class Allocate(a : List[typea], b : List[put], c : opn,
                           d : List[bindingD])
  extends block

abstract sealed class canon
final case class ConstC(a : nat) extends canon
final case class BoundC(a : nat) extends canon
final case class ApplyC(a : canon, b : canon) extends canon
final case class LambdaC(a : canon) extends canon
final case class Flex(a : nat, b : List[nat]) extends canon

abstract sealed class fault
final case class LogicalFailure() extends fault
final case class IllTyped() extends fault
final case class PatternError(a : List[typea],
                               b : (List[typea], (typea, (expr, expr))))
  extends fault
final case class DepthExceeded() extends fault

abstract sealed class frame[A, B]
final case class F[A, B](a : A, b : List[typea], c : List[bindingD], d : B)
  extends frame[A, B]

abstract sealed class config[A, B]
final case class St[A, B](a : List[typea],
                           b : List[(List[typea], (typea, (expr, expr)))],
                           c : List[frame[A, B]])
  extends config[A, B]

abstract sealed class outcome[A]
final case class Success[A](a : A) extends outcome[A]
final case class Rejected[A](a : fault) extends outcome[A]

abstract sealed class closure
final case class Cl(a : nat, b : List[typea], c : expr, d : goal,
                     e : List[bindingD])
  extends closure

abstract sealed class proposal[A]
final case class Ready[A](a : A) extends proposal[A]
final case class CheckPool[A](a : List[typea],
                               b : List[(List[typea], (typea, (expr, expr)))],
                               c : A)
  extends proposal[A]

def id[A] : A => A = ((x : A) => x)

def eq[A : equal](a : A, b : A) : Boolean = equal[A](a, b)

def Suc(n : nat) : nat = plus_nata(n, one_nata)

def up(f : nat => nat, i : nat) : nat =
  (equal_nata(i, zero_nata) match { case true => zero_nata
    case false => Suc(f(minus_nata(i, one_nata))) })

def rn(f : nat => nat, x1 : dB) : dB = (f, x1) match {
  case (f, Var(i)) => Var(f(i))
  case (f, App(a, b)) => App(rn(f, a), rn(f, b))
  case (f, Abs(a)) => Abs(rn(((aa : nat) => up(f, aa)), a))
}

def free(x0 : dB, i : nat) : Boolean = (x0, i) match {
  case (Var(j), i) => equal_nata(j, i)
  case (App(s, t), i) => free(s, i) || free(t, i)
  case (Abs(s), i) => free(s, plus_nata(i, one_nata))
}

def comp[A, B, C](f : A => B, g : C => A) : C => B = ((x : C) => f(g(x)))

def nth[A](x0 : List[A], n : nat) : A = (x0, n) match {
  case (x :: xs, n) =>
    (equal_nata(n, zero_nata) match { case true => x
      case false => nth[A](xs, minus_nata(n, one_nata)) })
}

def fold[A, B](f : A => B => B, x1 : List[A], s : B) : B = (f, x1, s) match {
  case (f, Nil, s) => s
  case (f, x :: xs, s) => fold[A, B](f, xs, (f(x))(s))
}

def rev[A](xs : List[A]) : List[A] =
  fold[A, List[A]](((a : A) => (b : List[A]) => a :: b), xs, Nil)

def less_nat(m : nat, n : nat) : Boolean = integer_of_nat(m) < integer_of_nat(n)

def upt(i : nat, j : nat) : List[nat] =
  (less_nat(i, j) match { case true => i :: upt(Suc(i), j) case false => Nil })

def length_tailrec[A](x0 : List[A], n : nat) : nat = (x0, n) match {
  case (Nil, n) => n
  case (x :: xs, n) => length_tailrec[A](xs, Suc(n))
}

def size_list[A](xs : List[A]) : nat = length_tailrec[A](xs, zero_nata)

def wk(n : nat, js : List[nat], i : nat) : nat =
  (less_nat(i, size_list[nat](js)) match { case true => nth[nat](js, i)
    case false => plus_nata(n, minus_nata(i, size_list[nat](js))) })

def find[A](uu : A => Boolean, x1 : List[A]) : Option[A] = (uu, x1) match {
  case (uu, Nil) => None
  case (p, x :: xs) =>
    (p(x) match { case true => Some[A](x) case false => find[A](p, xs) })
}

def maps[A, B](f : A => List[B], x1 : List[A]) : List[B] = (f, x1) match {
  case (f, Nil) => Nil
  case (f, x :: xs) => f(x) ++ maps[A, B](f, xs)
}

def nulla[A](x0 : List[A]) : Boolean = x0 match {
  case Nil => true
  case x :: xs => false
}

def spine(x0 : List[nat], t : dB) : dB = (x0, t) match {
  case (Nil, t) => t
  case (i :: js, t) => App(spine(js, t), Var(i))
}

def codeD(j : nat => nat, n : nat, x2 : canon) : dB = (j, n, x2) match {
  case (j, n, ConstC(c)) => Var(plus_nata(n, c))
  case (j, n, BoundC(i)) => Var(i)
  case (j, n, ApplyC(f, a)) => App(codeD(j, n, f), codeD(j, n, a))
  case (j, n, LambdaC(a)) => Abs(codeD(j, Suc(n), a))
  case (j, n, Flex(x, js)) => spine(js, Var(plus_nata(n, j(x))))
}

def runP(x0 : permu) : nat => nat = x0 match {
  case IdP() => id[nat]
  case Sw(i, j) =>
    ((k : nat) =>
      (equal_nata(k, i) match { case true => j
        case false => (equal_nata(k, j) match { case true => i case false => k
                        })
        }))
  case SeqP(p, q) => comp[nat, nat, nat](runP(p), runP(q))
  case Up(p) => ((a : nat) => up(runP(p), a))
}

def map[A, B](f : A => B, x1 : List[A]) : List[B] = (f, x1) match {
  case (f, Nil) => Nil
  case (f, x21 :: x22) => f(x21) :: map[A, B](f, x22)
}

def ren(f : nat => nat, x1 : obj) : obj = (f, x1) match {
  case (f, Co(c)) => Co(c)
  case (f, Ix(i)) => Ix(f(i))
  case (f, Ap(a, b)) => Ap(ren(f, a), ren(f, b))
  case (f, Lam(t)) => Lam(ren(((a : nat) => up(f, a)), t))
  case (f, Par(x, is)) => Par(x, map[nat, nat](f, is))
}

def denote(v : nat => obj, x1 : pat) : obj = (v, x1) match {
  case (v, Con(c)) => Co(c)
  case (v, Ind(i)) => Ix(i)
  case (v, Appa(a, b)) => Ap(denote(v, a), denote(v, b))
  case (v, Absa(t)) => Lam(denote(v, t))
  case (v, Hole(x, p)) => ren(runP(p), v(x))
}

def atS(xa0 : List[(nat, pat)], x : nat) : pat = (xa0, x) match {
  case (Nil, x) => Hole(x, IdP())
  case ((i, t) :: s, x) =>
    (equal_nata(i, x) match { case true => t case false => atS(s, x) })
}

def applyS(s : List[(nat, pat)], w : nat => obj) : nat => obj =
  ((x : nat) => denote(w, atS(s, x)))

def filter[A](p : A => Boolean, x1 : List[A]) : List[A] = (p, x1) match {
  case (p, Nil) => Nil
  case (p, x :: xs) =>
    (p(x) match { case true => x :: filter[A](p, xs)
      case false => filter[A](p, xs) })
}

def coords(ar : nat => nat, m : nat => nat => Boolean, x : nat) : List[nat] =
  filter[nat](m(x), upt(zero_nata, ar(x)))

def genericV(ar : nat => nat, m : nat => nat => Boolean) : nat => obj =
  ((x : nat) => Par(x, coords(ar, m, x)))

def mgu(ar : nat => nat, s : List[(nat, pat)],
         m : nat => nat => Boolean) : nat => obj
  =
  applyS(s, genericV(ar, m))

def ctx(l : List[typea], c : nat => typea, i : nat) : typea =
  (less_nat(i, size_list[typea](l)) match { case true => nth[typea](l, i)
    case false => c(minus_nata(i, size_list[typea](l))) })

def nat_of_integer(k : BigInt) : nat = Nat(max[BigInt](BigInt(0), k))

def dvd[A : equal : semidom_modulo](a : A, b : A) : Boolean =
  eq[A](modulo[A](b, a), zero[A])

def path(n : nat) : List[Boolean] =
  (equal_nata(n, zero_nata) match { case true => Nil
    case false => ! (dvd[nat](nat_of_integer(BigInt(2)),
                               minus_nata(n, one_nata))) ::
                    path(divide_nata(minus_nata(n, one_nata),
                                      nat_of_integer(BigInt(2))))
    })

def foldr[A, B](f : A => B => B, x1 : List[A]) : B => B = (f, x1) match {
  case (f, Nil) => id[B]
  case (f, x :: xs) => comp[B, B, B](f(x), foldr[A, B](f, xs))
}

def closeD(k : nat, t : dB) : dB =
  (equal_nata(k, zero_nata) match { case true => t
    case false => closeD(minus_nata(k, one_nata), Abs(t)) })

def lift(x0 : dB, k : nat) : dB = (x0, k) match {
  case (Var(i), k) =>
    (less_nat(i, k) match { case true => Var(i)
      case false => Var(plus_nata(i, one_nata)) })
  case (App(s, t), k) => App(lift(s, k), lift(t, k))
  case (Abs(s), k) => Abs(lift(s, plus_nata(k, one_nata)))
}

def expose(k : nat, t : dB) : dB =
  (equal_nata(k, zero_nata) match { case true => t
    case false => App(lift(expose(minus_nata(k, one_nata), t), zero_nata),
                       Var(zero_nata))
    })

def removeAll[A : equal](x : A, xa1 : List[A]) : List[A] = (x, xa1) match {
  case (x, Nil) => Nil
  case (x, y :: xs) =>
    (eq[A](x, y) match { case true => removeAll[A](x, xs)
      case false => y :: removeAll[A](x, xs) })
}

def membera[A : equal](x0 : List[A], y : A) : Boolean = (x0, y) match {
  case (Nil, y) => false
  case (x :: xs, y) => eq[A](x, y) || membera[A](xs, y)
}

def inserta[A : equal](x : A, xs : List[A]) : List[A] =
  (membera[A](xs, x) match { case true => xs case false => x :: xs })

def insert[A : equal](x : A, xa1 : set[A]) : set[A] = (x, xa1) match {
  case (x, seta(xs)) => seta[A](inserta[A](x, xs))
  case (x, coset(xs)) => coset[A](removeAll[A](x, xs))
}

def member[A : equal](x : A, xa1 : set[A]) : Boolean = (x, xa1) match {
  case (x, seta(xs)) => membera[A](xs, x)
  case (x, coset(xs)) => ! (membera[A](xs, x))
}

def meetM(m : nat => nat => Boolean,
           n : nat => nat => Boolean) : nat => nat => Boolean
  =
  ((x : nat) => (i : nat) => (m(x))(i) && (n(x))(i))

def seal(b : nat => nat => Boolean, x1 : answer) : answer = (b, x1) match {
  case (b, No()) => No()
  case (b, Yes(s, m)) => Yes(s, meetM(b, m))
}

def topM : nat => nat => Boolean = ((_ : nat) => (_ : nat) => true)

def map_option[A, B](f : A => B, x1 : Option[A]) : Option[B] = (f, x1) match {
  case (f, None) => None
  case (f, Some(x2)) => Some[B](f(x2))
}

def allow(p : nat => Boolean, i : nat) : Boolean =
  (equal_nata(i, zero_nata) match { case true => true
    case false => p(minus_nata(i, one_nata)) })

def fun_upd[A : equal, B](f : A => B, a : A, b : B) : A => B =
  ((x : A) => (eq[A](x, a) match { case true => b case false => f(x) }))

def permit(p : nat => Boolean, x1 : pat) : Option[nat => nat => Boolean] =
  (p, x1) match {
  case (p, Con(c)) => Some[nat => nat => Boolean](topM)
  case (p, Ind(i)) =>
    (p(i) match { case true => Some[nat => nat => Boolean](topM)
      case false => None })
  case (p, Absa(t)) => permit(((a : nat) => allow(p, a)), t)
  case (p, Appa(a, b)) =>
    (permit(p, a) match {
       case None => None
       case Some(m) =>
         map_option[nat => nat => Boolean,
                     nat =>
                       nat =>
                         Boolean](((aa : nat => nat => Boolean) =>
                                    meetM(m, aa)),
                                   permit(p, b))
     })
  case (p, Hole(x, r)) =>
    Some[nat =>
           nat =>
             Boolean](fun_upd[nat, nat =>
                                     Boolean](topM, x,
       comp[nat, Boolean, nat](p, runP(r))))
}

def narrow(x : nat, p : nat => Boolean, xa2 : answer) : answer = (x, p, xa2)
  match {
  case (x, p, No()) => No()
  case (x, p, Yes(s, m)) => (permit(p, atS(s, x)) match {
                               case None => No()
                               case Some(n) => Yes(s, meetM(m, n))
                             })
}

def trim(b : nat => nat => Boolean, x1 : List[nat], a : answer) : answer =
  (b, x1, a) match {
  case (b, Nil, a) => a
  case (b, x :: xs, a) => narrow(x, b(x), trim(b, xs, a))
}

def domains(x0 : typea) : List[typea] = x0 match {
  case Atom(k) => Nil
  case Fun(a, b) => domains(b) ++ List(a)
}

def entry(z : List[typea], i : nat) : typea =
  (less_nat(i, size_list[typea](z)) match { case true => nth[typea](z, i)
    case false => Atom(zero_nata) })

def doms(z : List[typea], x : nat) : List[typea] = domains(entry(z, x))

def meta(x : nat) : nat =
  plus_nata(times_nata(nat_of_integer(BigInt(2)), x), one_nata)

def indexD(i : nat) : nat =
  divide_nata(minus_nata(i, one_nata), nat_of_integer(BigInt(2)))

def pick[A](c : nat => A, h : nat => A, i : nat) : A =
  (equal_nata(meta(indexD(i)), i) match { case true => h(indexD(i))
    case false => c(i) })

def subst(x0 : dB, s : dB, k : nat) : dB = (x0, s, k) match {
  case (Var(i), s, k) =>
    (less_nat(k, i) match { case true => Var(minus_nata(i, one_nata))
      case false => (equal_nata(i, k) match { case true => s
                      case false => Var(i) })
      })
  case (App(t, u), s, k) => App(subst(t, s, k), subst(u, s, k))
  case (Abs(t), s, k) =>
    Abs(subst(t, lift(s, zero_nata), plus_nata(k, one_nata)))
}

def rootE(x0 : dB) : List[dB] = x0 match {
  case App(t, Var(i)) =>
    (equal_nata(i, zero_nata) && ! (free(t, zero_nata)) match {
      case true => List(subst(t, Var(one_nata), zero_nata)) case false => Nil })
  case Var(v) => Nil
  case App(v, App(vb, vc)) => Nil
  case App(v, Abs(vb)) => Nil
  case Abs(v) => Nil
}

def rootB(x0 : dB, a : dB) : List[dB] = (x0, a) match {
  case (Abs(t), a) => List(subst(t, a, zero_nata))
  case (Var(v), a) => Nil
  case (App(v, va), a) => Nil
}

def red(x0 : dB) : List[dB] = x0 match {
  case Var(i) => Nil
  case Abs(t) => rootE(t) ++ map[dB, dB](((a : dB) => Abs(a)), red(t))
  case App(f, a) =>
    rootB(f, a) ++
      (map[dB, dB](((u : dB) => App(u, a)), red(f)) ++
        map[dB, dB](((aa : dB) => App(f, aa)), red(a)))
}

def normalize(t : dB) : dB = (red(t) match {
                                case Nil => t
                                case u :: _ => normalize(u)
                              })

def coordD(x0 : dB) : nat = x0 match {
  case Var(i) => i
  case App(v, va) => zero_nata
  case Abs(v) => zero_nata
}

def pushD(x0 : canon, u : dB, a : canon) : canon = (x0, u, a) match {
  case (Flex(x, js), u, a) => Flex(x, coordD(normalize(u)) :: js)
  case (ConstC(v), u, a) => ApplyC(ConstC(v), a)
  case (BoundC(v), u, a) => ApplyC(BoundC(v), a)
  case (ApplyC(v, va), u, a) => ApplyC(ApplyC(v, va), a)
  case (LambdaC(v), u, a) => ApplyC(LambdaC(v), a)
}

def scan(n : nat, x1 : dB) : canon = (n, x1) match {
  case (n, Var(i)) =>
    (less_nat(i, n) match { case true => BoundC(i)
      case false => pick[canon](((a : nat) => ConstC(a)),
                                 ((x : nat) => Flex(x, Nil)), minus_nata(i, n))
      })
  case (n, Abs(t)) => LambdaC(scan(Suc(n), t))
  case (n, App(f, a)) => pushD(scan(n, f), a, scan(n, a))
}

def pushT[A](xa0 : List[Boolean], x : A, xa2 : indexT[A]) : indexT[A] =
  (xa0, x, xa2) match {
  case (Nil, x, Tip()) => Bin[A](Tip[A](), List(x), Tip[A]())
  case (Nil, x, Bin(a, xs, b)) => Bin[A](a, x :: xs, b)
  case (p :: ps, x, Tip()) =>
    (p match { case true => Bin[A](Tip[A](), Nil, pushT[A](ps, x, Tip[A]()))
      case false => Bin[A](pushT[A](ps, x, Tip[A]()), Nil, Tip[A]()) })
  case (p :: ps, x, Bin(a, xs, b)) =>
    (p match { case true => Bin[A](a, xs, pushT[A](ps, x, b))
      case false => Bin[A](pushT[A](ps, x, a), xs, b) })
}

def concat[A](xss : List[List[A]]) : List[A] =
  (foldr[List[A],
          List[A]](((a : List[A]) => (b : List[A]) => a ++ b), xss)).apply(Nil)

def list_all[A](p : A => Boolean, x1 : List[A]) : Boolean = (p, x1) match {
  case (p, Nil) => true
  case (p, x :: xs) => p(x) && list_all[A](p, xs)
}

def codomain(x0 : typea) : nat = x0 match {
  case Atom(k) => k
  case Fun(a, b) => codomain(b)
}

def results(z : List[typea], x : nat) : nat = codomain(entry(z, x))

def equal_dB(x0 : dB, x1 : dB) : Boolean = (x0, x1) match {
  case (App(x21, x22), Abs(x3)) => false
  case (Abs(x3), App(x21, x22)) => false
  case (Var(x1), Abs(x3)) => false
  case (Abs(x3), Var(x1)) => false
  case (Var(x1), App(x21, x22)) => false
  case (App(x21, x22), Var(x1)) => false
  case (Abs(x3), Abs(y3)) => equal_dB(x3, y3)
  case (App(x21, x22), App(y21, y22)) =>
    equal_dB(x21, y21) && equal_dB(x22, y22)
  case (Var(x1), Var(y1)) => equal_nata(x1, y1)
}

def equal_option[A : equal](x0 : Option[A], x1 : Option[A]) : Boolean = (x0, x1)
  match {
  case (None, Some(x2)) => false
  case (Some(x2), None) => false
  case (Some(x2), Some(y2)) => eq[A](x2, y2)
  case (None, None) => true
}

def equal_list[A : equal](x0 : List[A], x1 : List[A]) : Boolean = (x0, x1)
  match {
  case (Nil, x21 :: x22) => false
  case (x21 :: x22, Nil) => false
  case (x21 :: x22, y21 :: y22) => eq[A](x21, y21) && equal_list[A](x22, y22)
  case (Nil, Nil) => true
}

def lookup[A](x0 : List[A], i : nat) : Option[A] = (x0, i) match {
  case (Nil, i) => None
  case (x :: xs, i) =>
    (equal_nata(i, zero_nata) match { case true => Some[A](x)
      case false => lookup[A](xs, minus_nata(i, one_nata)) })
}

def distinct[A : equal](x0 : List[A]) : Boolean = x0 match {
  case Nil => true
  case x :: xs => ! (membera[A](xs, x)) && distinct[A](xs)
}

def checkNeu(ca : nat => typea, e : nat => List[typea], r : nat => nat,
              l : List[typea], x4 : canon) : Option[typea]
  =
  (ca, e, r, l, x4) match {
  case (ca, e, r, l, ConstC(c)) => Some[typea](ca(c))
  case (c, e, r, l, BoundC(i)) => lookup[typea](l, i)
  case (c, e, r, l, ApplyC(f, a)) =>
    (checkNeu(c, e, r, l, f) match {
       case None => None
       case Some(Atom(_)) => None
       case Some(Fun(aa, b)) =>
         (checkLong(c, e, r, l, a, aa) match { case true => Some[typea](b)
           case false => None })
     })
  case (c, e, r, l, LambdaC(v)) => None
  case (c, e, r, l, Flex(v, va)) => None
}

def checkLong(c : nat => typea, e : nat => List[typea], r : nat => nat,
               l : List[typea], x4 : canon, x5 : typea) : Boolean
  =
  (c, e, r, l, x4, x5) match {
  case (c, e, r, l, LambdaC(ba), Fun(a, b)) => checkLong(c, e, r, a :: l, ba, b)
  case (c, e, r, l, Flex(x, js), Atom(a)) =>
    distinct[nat](js) &&
      (list_all[nat](((i : nat) => less_nat(i, size_list[typea](l))), js) &&
        (equal_list[typea](map[nat, typea](((aa : nat) => nth[typea](l, aa)),
    js),
                            e(x)) &&
          equal_nata(a, r(x))))
  case (c, e, r, l, ConstC(v), Atom(a)) =>
    equal_option[typea](checkNeu(c, e, r, l, ConstC(v)), Some[typea](Atom(a)))
  case (c, e, r, l, BoundC(v), Atom(a)) =>
    equal_option[typea](checkNeu(c, e, r, l, BoundC(v)), Some[typea](Atom(a)))
  case (c, e, r, l, ApplyC(v, va), Atom(a)) =>
    equal_option[typea](checkNeu(c, e, r, l, ApplyC(v, va)),
                         Some[typea](Atom(a)))
  case (c, e, r, l, LambdaC(v), Atom(a)) =>
    equal_option[typea](checkNeu(c, e, r, l, LambdaC(v)), Some[typea](Atom(a)))
  case (c, e, r, l, ConstC(v), Fun(a, b)) => false
  case (c, e, r, l, BoundC(v), Fun(a, b)) => false
  case (c, e, r, l, ApplyC(v, va), Fun(a, b)) => false
  case (c, e, r, l, Flex(v, va), Fun(a, b)) => false
}

def freshC(x0 : canon) : Boolean = x0 match {
  case ConstC(c) => ! (equal_nata(meta(indexD(c)), c))
  case ApplyC(f, a) => freshC(f) && freshC(a)
  case LambdaC(b) => freshC(b)
  case BoundC(v) => true
  case Flex(v, va) => true
}

def resultT(x0 : typea) : typea = x0 match {
  case Fun(a, b) => b
  case Atom(i) => Atom(i)
}

def expandD(x0 : typea, t : dB) : dB = (x0, t) match {
  case (Atom(a), t) => t
  case (Fun(a, b), t) =>
    Abs(expandD(b, App(lift(t, zero_nata), expandD(a, Var(zero_nata)))))
}

def domainT(x0 : typea) : typea = x0 match {
  case Fun(a, b) => a
  case Atom(i) => Atom(i)
}

def shift[A](e : nat => A, i : nat, a : A) : nat => A =
  ((j : nat) =>
    (less_nat(j, i) match { case true => e(j)
      case false => (equal_nata(j, i) match { case true => a
                      case false => e(minus_nata(j, one_nata)) })
      }))

def headT(g : nat => typea, x1 : dB) : typea = (g, x1) match {
  case (g, Var(i)) => g(i)
  case (g, App(s, t)) => resultT(headT(g, s))
  case (g, Abs(t)) => Atom(zero_nata)
}

def decorate(g : nat => typea, x1 : dB, t : typea, b : Boolean) : dB =
  (g, x1, t, b) match {
  case (g, Abs(ta), t, b) =>
    Abs(decorate(shift[typea](g, zero_nata, domainT(t)), ta, resultT(t), true))
  case (g, Var(i), t, b) =>
    (b match { case true => expandD(t, Var(i)) case false => Var(i) })
  case (g, App(f, a), t, b) =>
    {
      val fa = headT(g, f) : typea
      val u =
        App(decorate(g, f, fa, false), decorate(g, a, domainT(fa), true)) : dB;
      (b match { case true => expandD(t, u) case false => u })
    }
}

def longForm(g : nat => typea, ta : typea, t : dB) : dB =
  decorate(g, normalize(t), ta, true)

def telescope(x0 : List[typea], t : typea) : typea = (x0, t) match {
  case (Nil, t) => t
  case (a :: l, t) => telescope(l, Fun(a, t))
}

def front(c : nat => typea, e : nat => List[typea], r : nat => nat,
           l : List[typea], ta : typea, t : dB) : canon
  =
  scan(size_list[typea](l),
        longForm(((a : nat) =>
                   ctx(l, ((aa : nat) =>
                            pick[typea](c,
 ((x : nat) => telescope(e(x), Atom(r(x)))), aa)),
                        a)),
                  ta, t))

def accepts(c : nat => typea, e : nat => List[typea], r : nat => nat,
             l : List[typea], ta : typea, t : dB) : Boolean
  =
  {
    val a = front(c, e, r, l, ta, t) : canon;
    checkLong(c, e, r, l, a, ta) &&
      (freshC(a) &&
        equal_dB(normalize(t),
                  normalize(codeD(((aa : nat) => meta(aa)), size_list[typea](l),
                                   a))))
  }

def patterned(c : nat => typea, z : List[typea],
               x2 : (List[typea], (typea, (dB, dB)))) : Boolean
  =
  (c, z, x2) match {
  case (c, z, (l, (t, (a, b)))) =>
    accepts(c, ((aa : nat) => doms(z, aa)), ((aa : nat) => results(z, aa)), l,
             t, a) &&
      accepts(c, ((aa : nat) => doms(z, aa)), ((aa : nat) => results(z, aa)), l,
               t, b)
}

def stepD(a : nat) : nat => nat =
  ((i : nat) => minus_nata((runP(Sw(zero_nata, a))).apply(i), one_nata))

def extendP(x0 : List[nat]) : permu = x0 match {
  case Nil => IdP()
  case a :: xs =>
    SeqP(Sw(zero_nata, a), Up(extendP(map[nat, nat](stepD(a), xs))))
}

def intern(x0 : canon) : pat = x0 match {
  case ConstC(c) => Con(c)
  case BoundC(i) => Ind(i)
  case LambdaC(a) => Absa(intern(a))
  case ApplyC(a, b) => Appa(intern(a), intern(b))
  case Flex(x, js) => Hole(x, extendP(js))
}

def internal(es : List[(canon, canon)]) : List[(pat, pat)] =
  map[(canon, canon),
       (pat, pat)](((a : (canon, canon)) =>
                     {
                       val (aa, b) = a : ((canon, canon));
                       (intern(aa), intern(b))
                     }),
                    es)

def formal(e : nat => List[typea], x : nat, i : nat) : typea =
  nth[typea](e(x), i)

def arity(e : nat => List[typea], x : nat) : nat = size_list[typea](e(x))

def residual(e : nat => List[typea], m : nat => nat => Boolean,
              x : nat) : List[typea]
  =
  map[nat, typea](((a : nat) => formal(e, x, a)),
                   coords(((a : nat) => arity(e, a)), m, x))

def readD(n : nat, w : nat => dB, x2 : obj) : dB = (n, w, x2) match {
  case (n, w, Ix(i)) => Var(i)
  case (n, w, Co(c)) => Var(plus_nata(n, c))
  case (n, w, Ap(a, b)) => App(readD(n, w, a), readD(n, w, b))
  case (n, w, Lam(a)) => Abs(readD(Suc(n), w, a))
  case (n, w, Par(x, js)) => rn(((a : nat) => wk(n, js, a)), w(x))
}

def plugD[A, B](e : A => List[B], u : A => obj, d : nat => dB, x : A) : dB =
  readD(size_list[B](e(x)), d, u(x))

def openSub(j : nat => nat, e : nat => List[typea], s : nat => dB, x : nat) : dB
  =
  expose(size_list[typea](e(x)), s(j(x)))

def answerD[A](e : nat => List[A], k : nat => List[typea],
                u : nat => obj) : nat => dB
  =
  ((a : nat) =>
    pick[dB](((aa : nat) => Var(aa)),
              ((x : nat) =>
                closeD(size_list[A](e(x)),
                        plugD[nat, A](e, u,
                                       ((aa : nat) =>
 openSub(((ab : nat) => meta(ab)), k, ((ab : nat) => Var(ab)), aa)),
                                       x))),
              a))

def scopeM(ar : nat => nat) : nat => nat => Boolean =
  ((x : nat) => (i : nat) => less_nat(i, ar(x)))

def finish(b : nat => nat => Boolean, x1 : answer) : answer = (b, x1) match {
  case (b, No()) => No()
  case (b, Yes(s, m)) =>
    seal(b, trim(b, map[(nat, pat),
                         nat](((a : (nat, pat)) => fst[nat, pat](a)), s),
                  Yes(s, m)))
}

def moveP(r : permu, x1 : pat) : pat = (r, x1) match {
  case (r, Con(c)) => Con(c)
  case (r, Ind(i)) => Ind((runP(r)).apply(i))
  case (r, Appa(a, b)) => Appa(moveP(r, a), moveP(r, b))
  case (r, Absa(a)) => Absa(moveP(Up(r), a))
  case (r, Hole(x, p)) => Hole(x, SeqP(r, p))
}

def replaceP(s : List[(nat, pat)], x1 : pat) : pat = (s, x1) match {
  case (s, Con(c)) => Con(c)
  case (s, Ind(i)) => Ind(i)
  case (s, Appa(a, b)) => Appa(replaceP(s, a), replaceP(s, b))
  case (s, Absa(a)) => Absa(replaceP(s, a))
  case (s, Hole(x, p)) => moveP(p, atS(s, x))
}

def rewriteE(x : nat, t : pat, es : List[(pat, pat)]) : List[(pat, pat)] =
  map[(pat, pat),
       (pat, pat)](((a : (pat, pat)) =>
                     {
                       val (aa, b) = a : ((pat, pat));
                       (replaceP(List((x, t)), aa), replaceP(List((x, t)), b))
                     }),
                    es)

def recordB(x : nat, t : pat, xa2 : answer) : answer = (x, t, xa2) match {
  case (x, t, No()) => No()
  case (x, t, Yes(s, m)) => Yes((x, replaceP(s, t)) :: s, m)
}

def sup_set[A : equal](x0 : set[A], a : set[A]) : set[A] = (x0, a) match {
  case (seta(xs), a) =>
    fold[A, set[A]](((aa : A) => (b : set[A]) => insert[A](aa, b)), xs, a)
  case (coset(xs), a) =>
    coset[A](filter[A](((x : A) => ! (member[A](x, a))), xs))
}

def bot_set[A] : set[A] = seta[A](Nil)

def varsP(x0 : pat) : set[nat] = x0 match {
  case Con(c) => bot_set[nat]
  case Ind(i) => bot_set[nat]
  case Appa(a, b) => sup_set[nat](varsP(a), varsP(b))
  case Absa(a) => varsP(a)
  case Hole(x, p) => insert[nat](x, bot_set[nat])
}

def flipP(x0 : permu) : permu = x0 match {
  case IdP() => IdP()
  case Sw(i, j) => Sw(i, j)
  case SeqP(p, q) => SeqP(flipP(q), flipP(p))
  case Up(p) => Up(flipP(p))
}

def orient(x : nat, p : permu, t : pat) : plan =
  (member[nat](x, varsP(t)) match { case true => Reject()
    case false => Assign(x, moveP(flipP(p), t)) })

def inspect(x0 : pat, x1 : pat) : plan = (x0, x1) match {
  case (Hole(x, r), Hole(y, q)) =>
    (equal_nata(x, y) match { case true => Same(x, r, q)
      case false => orient(x, r, Hole(y, q)) })
  case (Hole(x, r), Con(v)) => orient(x, r, Con(v))
  case (Hole(x, r), Ind(v)) => orient(x, r, Ind(v))
  case (Hole(x, r), Appa(v, va)) => orient(x, r, Appa(v, va))
  case (Hole(x, r), Absa(v)) => orient(x, r, Absa(v))
  case (Con(v), Hole(x, r)) => orient(x, r, Con(v))
  case (Ind(v), Hole(x, r)) => orient(x, r, Ind(v))
  case (Appa(v, va), Hole(x, r)) => orient(x, r, Appa(v, va))
  case (Absa(v), Hole(x, r)) => orient(x, r, Absa(v))
  case (Ind(i), Ind(j)) =>
    (equal_nata(i, j) match { case true => Pass(Nil) case false => Reject() })
  case (Con(i), Con(j)) =>
    (equal_nata(i, j) match { case true => Pass(Nil) case false => Reject() })
  case (Absa(t), Absa(u)) => Pass(List((t, u)))
  case (Appa(a, b), Appa(c, d)) => Pass(List((a, c), (b, d)))
  case (Con(v), Ind(va)) => Reject()
  case (Con(v), Appa(va, vb)) => Reject()
  case (Con(v), Absa(va)) => Reject()
  case (Ind(v), Con(va)) => Reject()
  case (Ind(v), Appa(va, vb)) => Reject()
  case (Ind(v), Absa(va)) => Reject()
  case (Appa(v, va), Con(vb)) => Reject()
  case (Appa(v, va), Ind(vb)) => Reject()
  case (Appa(v, va), Absa(vb)) => Reject()
  case (Absa(v), Con(va)) => Reject()
  case (Absa(v), Ind(va)) => Reject()
  case (Absa(v), Appa(va, vb)) => Reject()
}

def solve(x0 : List[(pat, pat)]) : answer = x0 match {
  case Nil => Yes(Nil, topM)
  case (a, b) :: es =>
    (inspect(a, b) match {
       case Reject() => No()
       case Pass(ds) => solve(ds ++ es)
       case Same(x, p, q) =>
         narrow(x, ((i : nat) =>
                     equal_nata((runP(p)).apply(i), (runP(q)).apply(i))),
                 solve(es))
       case Assign(x, t) => recordB(x, t, solve(rewriteE(x, t, es)))
     })
}

def miller(ar : nat => nat, es : List[(pat, pat)]) : answer =
  finish(scopeM(ar), solve(es))

def lower(c : nat => typea, e : nat => List[typea], r : nat => nat,
           s : List[(List[typea],
                      (typea,
                        (dB, dB)))]) : List[(List[typea],
      (typea, (canon, canon)))]
  =
  map[(List[typea], (typea, (dB, dB))),
       (List[typea],
         (typea,
           (canon,
             canon)))](((a : (List[typea], (typea, (dB, dB)))) =>
                         {
                           val (l, (t, (ta, u))) =
                             a : ((List[typea], (typea, (dB, dB))));
                           (l, (t, (front(c, e, r, l, t, ta),
                                     front(c, e, r, l, t, u))))
                         }),
                        s)

def erase(q : List[(List[typea],
                     (typea, (canon, canon)))]) : List[(canon, canon)]
  =
  map[(List[typea], (typea, (canon, canon))),
       (canon,
         canon)](((a : (List[typea], (typea, (canon, canon)))) =>
                   {
                     val (_, (_, (aa, b))) =
                       a : ((List[typea], (typea, (canon, canon))));
                     (aa, b)
                   }),
                  q)

def runTyped(c : nat => typea, e : nat => List[typea], r : nat => nat,
              s : List[(List[typea],
                         (typea,
                           (dB, dB)))]) : Option[(nat => List[typea],
           nat => dB)]
  =
  (miller(((a : nat) => arity(e, a)), internal(erase(lower(c, e, r, s))))
     match {
     case No() => None
     case Yes(sa, m) =>
       Some[(nat => List[typea],
              nat =>
                dB)]((((a : nat) => residual(e, m, a)),
                       answerD[typea](e, ((a : nat) => residual(e, m, a)),
                                       mgu(((a : nat) => arity(e, a)), sa, m))))
   })

def applyTy(uu : Option[typea], uv : Option[typea]) : Option[typea] = (uu, uv)
  match {
  case (Some(Fun(a, b)), Some(t)) =>
    (equal_typea(t, a) match { case true => Some[typea](b) case false => None })
  case (None, uv) => None
  case (Some(Atom(va)), uv) => None
  case (uu, None) => None
}

def infer(g : nat => typea, e : List[typea], l : List[typea],
           x3 : expr) : Option[typea]
  =
  (g, e, l, x3) match {
  case (g, e, l, Global(c)) => Some[typea](g(c))
  case (g, e, l, Bound(i)) => lookup[typea](l, i)
  case (g, e, l, Slot(i)) => lookup[typea](e, i)
  case (g, e, l, Apply(f, a)) => applyTy(infer(g, e, l, f), infer(g, e, l, a))
  case (g, e, l, Bind(a, b)) =>
    map_option[typea,
                typea](((ba : typea) => Fun(a, ba)), infer(g, e, a :: l, b))
}

def verifyEq(g : nat => typea,
              x1 : (List[typea], (typea, (expr, expr)))) : Boolean
  =
  (g, x1) match {
  case (g, (l, (t, (a, b)))) =>
    equal_option[typea](infer(g, Nil, l, a), Some[typea](t)) &&
      equal_option[typea](infer(g, Nil, l, b), Some[typea](t))
}

def eraseT(n : nat, x1 : expr) : dB = (n, x1) match {
  case (n, Global(c)) => Var(plus_nata(n, c))
  case (n, Bound(i)) => Var(i)
  case (n, Slot(i)) => Var(i)
  case (n, Apply(f, a)) => App(eraseT(n, f), eraseT(n, a))
  case (n, Bind(a, b)) => Abs(eraseT(Suc(n), b))
}

def eraseEq(x0 : (List[typea],
                   (typea, (expr, expr)))) : (List[typea], (typea, (dB, dB)))
  =
  x0 match {
  case (l, (t, (a, b))) =>
    (l, (t, (eraseT(size_list[typea](l), a), eraseT(size_list[typea](l), b))))
}

def world(c : nat => typea, z : List[typea]) : nat => typea =
  ((a : nat) => pick[typea](c, ((aa : nat) => entry(z, aa)), a))

def backend(c : nat => typea, z : List[typea],
             q : List[(List[typea], (typea, (expr, expr)))]) : verdict
  =
  (! (list_all[(List[typea],
                 (typea,
                   (expr,
                     expr)))](((a : (List[typea], (typea, (expr, expr)))) =>
                                verifyEq(world(c, z), a)),
                               q)) match {
    case true => TypeError()
    case false => (! (list_all[(List[typea],
                                 (typea,
                                   (dB, dB)))](((a : (List[typea],
               (typea, (dB, dB))))
          =>
         patterned(c, z, a)),
        map[(List[typea], (typea, (expr, expr))),
             (List[typea],
               (typea,
                 (dB, dB)))](((a : (List[typea], (typea, (expr, expr)))) =>
                               eraseEq(a)),
                              q))) match {
                    case true => NonPattern()
                    case false => (runTyped(c, ((a : nat) => doms(z, a)),
     ((a : nat) => results(z, a)),
     map[(List[typea], (typea, (expr, expr))),
          (List[typea],
            (typea,
              (dB, dB)))](((a : (List[typea], (typea, (expr, expr)))) =>
                            eraseEq(a)),
                           q))
                                     match {
                                     case None => NoSolution()
                                     case Some(a) => YesMGU(a)
                                   })
                    })
    })

def finisha(c : nat => typea, z : List[typea],
             q : List[(List[typea],
                        (typea,
                          (expr,
                            expr)))]) : List[(List[typea],
       (List[(List[typea], (typea, (expr, expr)))],
         (nat => List[typea], nat => dB)))]
  =
  (backend(c, z, q) match {
     case TypeError() => Nil
     case NonPattern() => Nil
     case NoSolution() => Nil
     case YesMGU(r) => List((z, (q, r)))
   })

def quoteD(g : nat => typea, k : nat, t : typea, x3 : dB) : expr = (g, k, t, x3)
  match {
  case (g, k, t, Var(i)) =>
    (less_nat(i, k) match { case true => Bound(i)
      case false => Global(minus_nata(i, k)) })
  case (g, k, t, App(f, a)) =>
    Apply(quoteD(g, k, headT(g, f), f), quoteD(g, k, domainT(headT(g, f)), a))
  case (g, k, ta, Abs(t)) =>
    Bind(domainT(ta),
          quoteD(shift[typea](g, zero_nata, domainT(ta)), Suc(k), resultT(ta),
                  t))
}

def propagate(j : nat, g : nat => typea, f : nat => Option[dB],
               x3 : expr) : expr
  =
  (j, g, f, x3) match {
  case (j, g, f, Global(i)) =>
    (equal_nata(meta(indexD(i)), i) && less_nat(indexD(i), j) match {
      case true => (f(i) match {
                      case None => Global(i)
                      case Some(a) => quoteD(g, zero_nata, g(i), a)
                    })
      case false => Global(i) })
  case (j, g, f, Apply(a, b)) =>
    Apply(propagate(j, g, f, a), propagate(j, g, f, b))
  case (j, g, f, Bind(a, b)) => Bind(a, propagate(j, g, f, b))
  case (j, g, f, Bound(v)) => Bound(v)
  case (j, g, f, Slot(v)) => Slot(v)
}

def rigid(k : nat, x1 : dB) : Boolean = (k, x1) match {
  case (k, Var(i)) =>
    less_nat(i, k) ||
      ! (equal_nata(meta(indexD(minus_nata(i, k))), minus_nata(i, k)))
  case (k, App(a, b)) => rigid(k, a) && rigid(k, b)
  case (k, Abs(t)) => rigid(Suc(k), t)
}

def images(v : verdict) : nat => Option[dB] =
  (v match {
     case TypeError() => ((_ : nat) => None)
     case NonPattern() => ((_ : nat) => None)
     case NoSolution() => ((_ : nat) => None)
     case YesMGU((_, m)) =>
       ((i : nat) =>
         {
           val t = normalize(m(i)) : dB;
           (rigid(zero_nata, t) match { case true => Some[dB](t)
             case false => None })
         })
   })

def frozen(c : nat => typea, z : List[typea],
            q : List[(List[typea], (typea, (expr, expr)))]) : nat => Option[dB]
  =
  images(backend(c, z, q))

def constrain(c : nat => typea, z : List[typea],
               q : List[(List[typea], (typea, (expr, expr)))], l : List[typea],
               t : typea, a : expr,
               b : expr) : List[(List[typea], (typea, (expr, expr)))]
  =
  {
    val f = frozen(c, z, q) : (nat => Option[dB]);
    (l, (t, (propagate(size_list[typea](z), world(c, z), f, a),
              propagate(size_list[typea](z), world(c, z), f, b)))) ::
      q
  }

def insertB[A](p : nat, b : A, d : (indexT[A], List[A])) : (indexT[A], List[A])
  =
  (pushT[A](path(p), b, fst[indexT[A], List[A]](d)),
    b :: snd[indexT[A], List[A]](d))

def acceptsV(x0 : verdict) : Boolean = x0 match {
  case YesMGU(r) => true
  case TypeError() => false
  case NonPattern() => false
  case NoSolution() => false
}

def extend(z : List[typea], l : List[typea], x : List[typea]) : List[typea] =
  z ++ map[typea, typea](((a : typea) => telescope(l, a)), x)

def raiseOver(n : nat, k : nat, t : expr) : expr =
  (equal_nata(k, zero_nata) match { case true => t
    case false => Apply(raiseOver(n, minus_nata(k, one_nata), t),
                         Bound(minus_nata(n, k)))
    })

def refTerm(n : nat, x1 : bindingD) : expr = (n, x1) match {
  case (n, Eigen(k)) => Bound(minus_nata(n, Suc(k)))
  case (n, Logic(x, k)) => raiseOver(n, k, Global(meta(x)))
}

def readSlot(n : nat, e : List[bindingD], i : nat) : expr =
  (lookup[bindingD](e, i) match {
     case None => Slot(zero_nata)
     case Some(a) => refTerm(n, a)
   })

def load(e : List[bindingD], n : nat, x2 : List[put],
          s : List[expr]) : List[expr]
  =
  (e, n, x2, s) match {
  case (e, n, Nil, s) => s
  case (e, n, PutConst(p) :: c, s) => load(e, n, c, Global(p) :: s)
  case (e, n, PutBound(i) :: c, s) => load(e, n, c, Bound(i) :: s)
  case (e, n, PutSlot(k, i) :: c, s) =>
    load(e, n, c, readSlot(plus_nata(k, n), e, i) :: s)
  case (e, n, MakeApp() :: c, b :: a :: s) => load(e, n, c, Apply(a, b) :: s)
  case (e, n, MakeLam(a) :: c, b :: s) => load(e, n, c, Bind(a, b) :: s)
  case (e, n, MakeApp() :: va, Nil) => Nil
  case (e, n, MakeApp() :: va, List(v)) => Nil
  case (e, n, MakeLam(vb) :: va, Nil) => Nil
}

def arg(l : List[typea], e : List[bindingD], c : List[put]) : expr =
  (load(e, size_list[typea](l), c, Nil) match {
     case Nil => Slot(zero_nata)
     case List(a) => a
     case _ :: _ :: _ => Slot(zero_nata)
   })

def alloc(z : List[typea], l : List[typea], x : List[typea],
           e : List[bindingD]) : List[bindingD]
  =
  map[nat, bindingD](((i : nat) => Logic(i, size_list[typea](l))),
                      upt(size_list[typea](z),
                           plus_nata(size_list[typea](z),
                                      size_list[typea](x)))) ++
    e

def enter[A](c : nat => typea, d : A, l : List[typea], t : expr,
              za : List[typea], q : List[(List[typea], (typea, (expr, expr)))],
              gs : List[frame[A, opn]], x7 : block) : List[config[A, opn]]
  =
  (c, d, l, t, za, q, gs, x7) match {
  case (c, d, l, t, za, q, gs, Allocate(x, h, b, z)) =>
    {
      val w = extend(za, l, x) : (List[typea])
      val f = alloc(za, l, x, z) : (List[bindingD])
      val r =
        constrain(c, w, q, l, Atom(zero_nata), t,
                   arg(l, f, h)) : (List[(List[typea], (typea, (expr, expr)))]);
      (acceptsV(backend(c, w, r)) match {
        case true => List(St[A, opn](w, r, F[A, opn](d, l, f, b) :: gs))
        case false => Nil })
    }
}

def lookupT[A](x0 : indexT[A], uu : List[Boolean]) : List[A] = (x0, uu) match {
  case (Tip(), uu) => Nil
  case (Bin(a, xs, b), Nil) => xs
  case (Bin(a, xs, b), p :: ps) =>
    lookupT[A]((p match { case true => b case false => a }), ps)
}

def tick(c : nat => typea,
          x1 : config[(indexT[block], List[block]),
                       opn]) : List[config[(indexT[block], List[block]), opn]]
  =
  (c, x1) match {
  case (c, St(z, q, Nil)) => Nil
  case (c, St(z, q, F(d, l, e, Proceed()) :: gs)) =>
    List(St[(indexT[block], List[block]), opn](z, q, gs))
  case (c, St(z, q, F(d, l, e, Unify(t, a, b)) :: gs)) =>
    {
      val r =
        constrain(c, z, q, l, t, arg(l, e, a),
                   arg(l, e, b)) : (List[(List[typea], (typea, (expr, expr)))]);
      (acceptsV(backend(c, z, r)) match {
        case true => List(St[(indexT[block], List[block]), opn](z, r, gs))
        case false => Nil })
    }
  case (c, St(z, q, F(d, l, e, Seq(a, b)) :: gs)) =>
    List(St[(indexT[block], List[block]),
             opn](z, q,
                   F[(indexT[block], List[block]), opn](d, l, e, a) ::
                     F[(indexT[block], List[block]), opn](d, l, e, b) :: gs))
  case (c, St(z, q, F(d, l, e, TryElse(a, b)) :: gs)) =>
    List(St[(indexT[block], List[block]),
             opn](z, q, F[(indexT[block], List[block]), opn](d, l, e, a) :: gs),
          St[(indexT[block], List[block]),
              opn](z, q,
                    F[(indexT[block], List[block]), opn](d, l, e, b) :: gs))
  case (c, St(z, q, F(d, l, e, NewName(aa, a)) :: gs)) =>
    List(St[(indexT[block], List[block]),
             opn](z, q,
                   F[(indexT[block], List[block]),
                      opn](d, aa :: l, Eigen(size_list[typea](l)) :: e, a) ::
                     gs))
  case (c, St(z, q, F(d, l, e, NewVar(aa, a)) :: gs)) =>
    List(St[(indexT[block], List[block]),
             opn](extend(z, l, List(aa)), q,
                   F[(indexT[block], List[block]),
                      opn](d, l, alloc(z, l, List(aa), e), a) ::
                     gs))
  case (c, St(z, q, F(d, l, e, Augment(p, x, h, b, a)) :: gs)) =>
    List(St[(indexT[block], List[block]),
             opn](z, q,
                   F[(indexT[block], List[block]),
                      opn](insertB[block](p, Allocate(x, h, b, e), d), l, e,
                            a) ::
                     gs))
  case (c, St(z, q, F(d, l, e, Execute(p, t)) :: gs)) =>
    maps[block,
          config[(indexT[block], List[block]),
                  opn]](((a : block) =>
                          enter[(indexT[block],
                                  List[block])](c, d, l, arg(l, e, t), z, q, gs,
         a)),
                         lookupT[block](fst[indexT[block], List[block]](d),
 path(p)))
  case (c, St(z, q, F(d, l, e, MetaCall(t)) :: gs)) =>
    maps[block,
          config[(indexT[block], List[block]),
                  opn]](((a : block) =>
                          enter[(indexT[block],
                                  List[block])](c, d, l, arg(l, e, t), z, q, gs,
         a)),
                         snd[indexT[block], List[block]](d))
}

def drive(c : nat => typea,
           x1 : List[(nat, config[(indexT[block], List[block]), opn])],
           acc : List[(List[typea],
                        (List[(List[typea], (typea, (expr, expr)))],
                          (nat => List[typea],
                            nat =>
                              dB)))]) : List[(List[typea],
       (List[(List[typea], (typea, (expr, expr)))],
         (nat => List[typea], nat => dB)))]
  =
  (c, x1, acc) match {
  case (c, Nil, acc) =>
    rev[(List[typea],
          (List[(List[typea], (typea, (expr, expr)))],
            (nat => List[typea], nat => dB)))](acc)
  case (c, (n, St(z, q, gs)) :: cs, acc) =>
    (equal_nata(n, zero_nata) match { case true => drive(c, cs, acc)
      case false => (nulla[frame[(indexT[block], List[block]), opn]](gs) match {
                      case true => drive(c, cs,
  rev[(List[typea],
        (List[(List[typea], (typea, (expr, expr)))],
          (nat => List[typea], nat => dB)))](finisha(c, z, q)) ++
    acc)
                      case false => drive(c,
   map[config[(indexT[block], List[block]), opn],
        (nat, config[(indexT[block], List[block]),
                      opn])](((a : config[(indexT[block], List[block]), opn]) =>
                               (minus_nata(n, one_nata), a)),
                              tick(c, St[(indexT[block], List[block]),
  opn](z, q, gs))) ++
     cs,
   acc)
                      })
      })
}

def wam(n : nat, u : nat => typea,
         v : config[(indexT[block], List[block]),
                     opn]) : List[(List[typea],
                                    (List[(List[typea], (typea, (expr, expr)))],
                                      (nat => List[typea], nat => dB)))]
  =
  drive(u, List((n, v)), Nil)

def lead(x0 : expr) : Option[nat] = x0 match {
  case Global(p) => Some[nat](p)
  case Apply(f, a) => lead(f)
  case Bound(v) => None
  case Slot(v) => None
  case Bind(v, va) => None
}

def emit(k : nat, x1 : expr, c : List[put]) : List[put] = (k, x1, c) match {
  case (k, Global(p), c) =>
    PutConst(times_nata(nat_of_integer(BigInt(2)), p)) :: c
  case (k, Bound(i), c) => PutBound(i) :: c
  case (k, Slot(i), c) => PutSlot(k, i) :: c
  case (k, Apply(a, b), c) => emit(k, a, emit(k, b, MakeApp() :: c))
  case (k, Bind(a, b), c) => emit(Suc(k), b, MakeLam(a) :: c)
}

def pack(t : expr) : List[put] = emit(zero_nata, t, Nil)

def compile(x0 : goal) : opn = x0 match {
  case Done() => Proceed()
  case Eq(t, a, b) => Unify(t, pack(a), pack(b))
  case Both(a, b) => Seq(compile(a), compile(b))
  case Either(a, b) => TryElse(compile(a), compile(b))
  case AllG(aa, a) => NewName(aa, compile(a))
  case ExG(aa, a) => NewVar(aa, compile(a))
  case Local(p, x, h, b, a) => Augment(p, x, pack(h), compile(b), compile(a))
  case Call(p, a) => Execute(p, pack(a))
  case Dyn(a) => MetaCall(pack(a))
}

def boot[A](i : A, x : List[typea], g : goal) : config[A, opn] =
  St[A, opn](x, Nil,
              List(F[A, opn](i, Nil, alloc(Nil, Nil, x, Nil), compile(g))))

def render(n : nat, e : List[bindingD], x2 : expr) : expr = (n, e, x2) match {
  case (n, e, Global(p)) => Global(times_nata(nat_of_integer(BigInt(2)), p))
  case (n, e, Bound(i)) => Bound(i)
  case (n, e, Slot(i)) => readSlot(n, e, i)
  case (n, e, Apply(f, a)) => Apply(render(n, e, f), render(n, e, a))
  case (n, e, Bind(a, b)) => Bind(a, render(Suc(n), e, b))
}

def predOf(x0 : closure) : nat = x0 match {
  case Cl(p, x, h, b, z) => p
}

def fire[A](c : nat => typea, d : A, l : List[typea], t : expr,
             za : List[typea], q : List[(List[typea], (typea, (expr, expr)))],
             gs : List[frame[A, goal]], x7 : closure) : List[config[A, goal]]
  =
  (c, d, l, t, za, q, gs, x7) match {
  case (c, d, l, t, za, q, gs, Cl(p, x, h, b, z)) =>
    {
      val w = extend(za, l, x) : (List[typea])
      val f = alloc(za, l, x, z) : (List[bindingD])
      val r =
        constrain(c, w, q, l, Atom(zero_nata), t,
                   render(size_list[typea](l), f,
                           h)) : (List[(List[typea], (typea, (expr, expr)))]);
      (acceptsV(backend(c, w, r)) match {
        case true => List(St[A, goal](w, r, F[A, goal](d, l, f, b) :: gs))
        case false => Nil })
    }
}

def map_filter[A, B](f : A => Option[B], x1 : List[A]) : List[B] = (f, x1)
  match {
  case (f, Nil) => Nil
  case (f, x :: xs) => (f(x) match {
                          case None => map_filter[A, B](f, xs)
                          case Some(y) => y :: map_filter[A, B](f, xs)
                        })
}

def step(c : nat => typea,
          x1 : config[List[closure], goal]) : List[config[List[closure], goal]]
  =
  (c, x1) match {
  case (c, St(z, q, Nil)) => Nil
  case (c, St(z, q, F(d, l, e, Done()) :: gs)) =>
    List(St[List[closure], goal](z, q, gs))
  case (c, St(z, q, F(d, l, e, Eq(t, a, b)) :: gs)) =>
    {
      val r =
        constrain(c, z, q, l, t, render(size_list[typea](l), e, a),
                   render(size_list[typea](l), e,
                           b)) : (List[(List[typea], (typea, (expr, expr)))]);
      (acceptsV(backend(c, z, r)) match {
        case true => List(St[List[closure], goal](z, r, gs)) case false => Nil
        })
    }
  case (c, St(z, q, F(d, l, e, Both(a, b)) :: gs)) =>
    List(St[List[closure],
             goal](z, q,
                    F[List[closure], goal](d, l, e, a) ::
                      F[List[closure], goal](d, l, e, b) :: gs))
  case (c, St(z, q, F(d, l, e, Either(a, b)) :: gs)) =>
    List(St[List[closure],
             goal](z, q, F[List[closure], goal](d, l, e, a) :: gs),
          St[List[closure],
              goal](z, q, F[List[closure], goal](d, l, e, b) :: gs))
  case (c, St(z, q, F(d, l, e, AllG(aa, a)) :: gs)) =>
    List(St[List[closure],
             goal](z, q,
                    F[List[closure],
                       goal](d, aa :: l, Eigen(size_list[typea](l)) :: e, a) ::
                      gs))
  case (c, St(z, q, F(d, l, e, ExG(aa, a)) :: gs)) =>
    List(St[List[closure],
             goal](extend(z, l, List(aa)), q,
                    F[List[closure], goal](d, l, alloc(z, l, List(aa), e), a) ::
                      gs))
  case (c, St(z, q, F(d, l, e, Local(p, x, h, b, a)) :: gs)) =>
    List(St[List[closure],
             goal](z, q,
                    F[List[closure], goal](Cl(p, x, h, b, e) :: d, l, e, a) ::
                      gs))
  case (c, St(z, q, F(d, l, e, Call(p, t)) :: gs)) =>
    concat[config[List[closure],
                   goal]](map_filter[closure,
                                      List[config[List[closure],
           goal]]](((x : closure) =>
                     (equal_nata(predOf(x), p) match {
                       case true => Some[List[config[List[closure],
              goal]]](fire[List[closure]](c, d, l,
   render(size_list[typea](l), e, t), z, q, gs, x))
                       case false => None })),
                    d))
  case (c, St(z, q, F(d, l, e, Dyn(t)) :: gs)) =>
    maps[closure,
          config[List[closure],
                  goal]](((a : closure) =>
                           fire[List[closure]](c, d, l,
        render(size_list[typea](l), e, t), z, q, gs, a)),
                          d)
}

def naive(n : nat, c : nat => typea,
           x2 : config[List[closure],
                        goal]) : List[(List[typea],
(List[(List[typea], (typea, (expr, expr)))], (nat => List[typea], nat => dB)))]
  =
  (n, c, x2) match {
  case (n, c, St(z, q, gs)) =>
    (equal_nata(n, zero_nata) match { case true => Nil
      case false => (nulla[frame[List[closure], goal]](gs) match {
                      case true => finisha(c, z, q)
                      case false => maps[config[List[closure], goal],
  (List[typea],
    (List[(List[typea], (typea, (expr, expr)))],
      (nat => List[typea],
        nat =>
          dB)))](((a : config[List[closure], goal]) =>
                   naive(minus_nata(n, one_nata), c, a)),
                  step(c, St[List[closure], goal](z, q, gs)))
                      })
      })
}

def assemble(x0 : closure) : block = x0 match {
  case Cl(p, x, h, b, z) => Allocate(x, pack(h), compile(b), z)
}

def link(x0 : List[closure]) : (indexT[block], List[block]) = x0 match {
  case Nil => (Tip[block](), Nil)
  case c :: cs => insertB[block](predOf(c), assemble(c), link(cs))
}

def checkG(g : nat => typea, e : List[typea], x2 : goal) : Boolean = (g, e, x2)
  match {
  case (g, e, Done()) => true
  case (g, e, Eq(ta, t, u)) =>
    equal_option[typea](infer(g, e, Nil, t), Some[typea](ta)) &&
      equal_option[typea](infer(g, e, Nil, u), Some[typea](ta))
  case (g, e, Both(a, b)) => checkG(g, e, a) && checkG(g, e, b)
  case (g, e, Either(a, b)) => checkG(g, e, a) && checkG(g, e, b)
  case (g, e, AllG(aa, a)) => checkG(g, aa :: e, a)
  case (g, e, ExG(aa, a)) => checkG(g, aa :: e, a)
  case (g, e, Local(p, x, h, b, a)) =>
    equal_option[nat](lead(h), Some[nat](p)) &&
      (equal_option[typea](infer(g, x ++ e, Nil, h),
                            Some[typea](Atom(zero_nata))) &&
        (checkG(g, x ++ e, b) && checkG(g, e, a)))
  case (g, e, Call(p, t)) =>
    equal_option[nat](lead(t), Some[nat](p)) &&
      equal_option[typea](infer(g, e, Nil, t), Some[typea](Atom(zero_nata)))
  case (g, e, Dyn(t)) =>
    equal_option[typea](infer(g, e, Nil, t), Some[typea](Atom(zero_nata)))
}

def alternatives[A](x0 : List[outcome[A]]) : List[outcome[A]] = x0 match {
  case Nil => List(Rejected[A](LogicalFailure()))
  case x :: xs => x :: xs
}

def firstBad(c : nat => typea, z : List[typea],
              q : List[(List[typea],
                         (typea,
                           (expr,
                             expr)))]) : Option[(List[typea],
          (typea, (expr, expr)))]
  =
  find[(List[typea],
         (typea,
           (expr,
             expr)))](((qa : (List[typea], (typea, (expr, expr)))) =>
                        ! (patterned(c, z, eraseEq(qa)))),
                       q)

def diagnose(c : nat => typea, z : List[typea],
              q : List[(List[typea],
                         (typea,
                           (expr,
                             expr)))]) : outcome[(nat => List[typea],
           nat => dB)]
  =
  (backend(c, z, q) match {
     case TypeError() => Rejected[(nat => List[typea], nat => dB)](IllTyped())
     case NonPattern() =>
       (firstBad(c, z, q) match {
          case None => Rejected[(nat => List[typea], nat => dB)](IllTyped())
          case Some(qa) =>
            Rejected[(nat => List[typea], nat => dB)](PatternError(z, qa))
        })
     case NoSolution() =>
       Rejected[(nat => List[typea], nat => dB)](LogicalFailure())
     case YesMGU(a) => Success[(nat => List[typea], nat => dB)](a)
   })

def relabel[A, B](f : A => B, x1 : outcome[A]) : outcome[B] = (f, x1) match {
  case (f, Success(x)) => Success[B](f(x))
  case (f, Rejected(r)) => Rejected[B](r)
}

def terminal(c : nat => typea, z : List[typea],
              q : List[(List[typea],
                         (typea,
                           (expr,
                             expr)))]) : outcome[(List[typea],
           (List[(List[typea], (typea, (expr, expr)))],
             (nat => List[typea], nat => dB)))]
  =
  relabel[(nat => List[typea], nat => dB),
           (List[typea],
             (List[(List[typea], (typea, (expr, expr)))],
               (nat => List[typea],
                 nat =>
                   dB)))](((r : (nat => List[typea], nat => dB)) =>
                            (z, (q, r))),
                           diagnose(c, z, q))

def scana[A, B](f : (nat => typea) =>
                      (config[A, B]) => List[outcome[config[A, B]]],
                 c : nat => typea, n : nat,
                 x3 : outcome[config[A, B]]) : List[outcome[(List[typea],
                      (List[(List[typea], (typea, (expr, expr)))],
                        (nat => List[typea], nat => dB)))]]
  =
  (f, c, n, x3) match {
  case (f, c, n, Rejected(r)) =>
    List(Rejected[(List[typea],
                    (List[(List[typea], (typea, (expr, expr)))],
                      (nat => List[typea], nat => dB)))](r))
  case (f, c, n, Success(St(z, q, gs))) =>
    (equal_nata(n, zero_nata) match {
      case true => List(Rejected[(List[typea],
                                   (List[(List[typea], (typea, (expr, expr)))],
                                     (nat => List[typea],
                                       nat => dB)))](DepthExceeded()))
      case false => (nulla[frame[A, B]](gs) match {
                      case true => List(terminal(c, z, q))
                      case false => maps[outcome[config[A, B]],
  outcome[(List[typea],
            (List[(List[typea], (typea, (expr, expr)))],
              (nat => List[typea],
                nat =>
                  dB)))]](((a : outcome[config[A, B]]) =>
                            scana[A, B](f, c, minus_nata(n, one_nata), a)),
                           alternatives[config[A,
        B]]((f(c))(St[A, B](z, q, gs))))
                      })
      })
}

def rigidEnv(c : nat => typea, p : nat) : typea =
  c(times_nata(nat_of_integer(BigInt(2)), p))

def visible(x : List[typea], m : nat => dB) : List[dB] =
  map[nat, dB](((i : nat) => normalize(m(meta(i)))),
                upt(zero_nata, size_list[typea](x)))

def checkRule(g : nat => typea, x1 : clause) : Boolean = (g, x1) match {
  case (g, Rule(p, e, h, b)) =>
    equal_option[nat](lead(h), Some[nat](p)) &&
      (equal_option[typea](infer(g, e, Nil, h), Some[typea](Atom(zero_nata))) &&
        checkG(g, e, b))
}

def typecheck(c : nat => typea, p : List[clause], x : List[typea],
               g : goal) : Boolean
  =
  checkG(((a : nat) => rigidEnv(c, a)), x, g) &&
    list_all[clause](((a : clause) =>
                       checkRule(((aa : nat) => rigidEnv(c, aa)), a)),
                      p)

def decide[A](c : nat => typea, x1 : proposal[A]) : outcome[A] = (c, x1) match {
  case (c, Ready(a)) => Success[A](a)
  case (c, CheckPool(z, q, a)) =>
    relabel[(nat => List[typea], nat => dB),
             A](((_ : (nat => List[typea], nat => dB)) => a), diagnose(c, z, q))
}

def closeRule(x0 : clause) : closure = x0 match {
  case Rule(p, x, h, b) => Cl(p, x, h, b, Nil)
}

def executeWam(n : nat, c : nat => typea, p : List[clause], x : List[typea],
                g : goal) : List[(List[typea],
                                   (List[(List[typea], (typea, (expr, expr)))],
                                     (nat => List[typea], nat => dB)))]
  =
  (typecheck(c, p, x, g) match {
    case true => wam(n, c,
                      boot[(indexT[block],
                             List[block])](link(map[clause,
             closure](((a : clause) => closeRule(a)), p)),
    x, g))
    case false => Nil })

def tryBlock[A](c : nat => typea, d : A, l : List[typea], a : expr,
                 za : List[typea],
                 q : List[(List[typea], (typea, (expr, expr)))],
                 gs : List[frame[A, opn]],
                 x7 : block) : proposal[config[A, opn]]
  =
  (c, d, l, a, za, q, gs, x7) match {
  case (c, d, l, a, za, q, gs, Allocate(x, h, b, z)) =>
    {
      val w = extend(za, l, x) : (List[typea])
      val f = alloc(za, l, x, z) : (List[bindingD])
      val r =
        constrain(c, w, q, l, Atom(zero_nata), a,
                   arg(l, f, h)) : (List[(List[typea], (typea, (expr, expr)))]);
      CheckPool[config[A, opn]](w, r,
                                 St[A, opn](w, r, F[A, opn](d, l, f, b) :: gs))
    }
}

def proposeVM(c : nat => typea,
               x1 : config[(indexT[block], List[block]),
                            opn]) : List[proposal[config[(indexT[block],
                   List[block]),
                  opn]]]
  =
  (c, x1) match {
  case (c, St(z, q, F(d, l, e, Unify(t, a, b)) :: gs)) =>
    {
      val r =
        constrain(c, z, q, l, t, arg(l, e, a),
                   arg(l, e, b)) : (List[(List[typea], (typea, (expr, expr)))]);
      List(CheckPool[config[(indexT[block], List[block]),
                             opn]](z, r,
                                    St[(indexT[block], List[block]),
opn](z, r, gs)))
    }
  case (c, St(z, q, F(d, l, e, Execute(p, t)) :: gs)) =>
    map[block,
         proposal[config[(indexT[block], List[block]),
                          opn]]](((a : block) =>
                                   tryBlock[(indexT[block],
      List[block])](c, d, l, arg(l, e, t), z, q, gs, a)),
                                  lookupT[block](fst[indexT[block],
              List[block]](d),
          path(p)))
  case (c, St(z, q, F(d, l, e, MetaCall(t)) :: gs)) =>
    map[block,
         proposal[config[(indexT[block], List[block]),
                          opn]]](((a : block) =>
                                   tryBlock[(indexT[block],
      List[block])](c, d, l, arg(l, e, t), z, q, gs, a)),
                                  snd[indexT[block], List[block]](d))
  case (c, St(v, va, Nil)) =>
    map[config[(indexT[block], List[block]), opn],
         proposal[config[(indexT[block], List[block]),
                          opn]]](((a : config[(indexT[block], List[block]),
       opn])
                                    =>
                                   Ready[config[(indexT[block], List[block]),
         opn]](a)),
                                  tick(c,
St[(indexT[block], List[block]), opn](v, va, Nil)))
  case (c, St(v, va, F(ve, vf, vg, Proceed()) :: vd)) =>
    map[config[(indexT[block], List[block]), opn],
         proposal[config[(indexT[block], List[block]),
                          opn]]](((a : config[(indexT[block], List[block]),
       opn])
                                    =>
                                   Ready[config[(indexT[block], List[block]),
         opn]](a)),
                                  tick(c,
St[(indexT[block], List[block]),
    opn](v, va,
          F[(indexT[block], List[block]), opn](ve, vf, vg, Proceed()) :: vd)))
  case (c, St(v, va, F(ve, vf, vg, Seq(vi, vj)) :: vd)) =>
    map[config[(indexT[block], List[block]), opn],
         proposal[config[(indexT[block], List[block]),
                          opn]]](((a : config[(indexT[block], List[block]),
       opn])
                                    =>
                                   Ready[config[(indexT[block], List[block]),
         opn]](a)),
                                  tick(c,
St[(indexT[block], List[block]),
    opn](v, va,
          F[(indexT[block], List[block]), opn](ve, vf, vg, Seq(vi, vj)) :: vd)))
  case (c, St(v, va, F(ve, vf, vg, TryElse(vi, vj)) :: vd)) =>
    map[config[(indexT[block], List[block]), opn],
         proposal[config[(indexT[block], List[block]),
                          opn]]](((a : config[(indexT[block], List[block]),
       opn])
                                    =>
                                   Ready[config[(indexT[block], List[block]),
         opn]](a)),
                                  tick(c,
St[(indexT[block], List[block]),
    opn](v, va,
          F[(indexT[block], List[block]), opn](ve, vf, vg, TryElse(vi, vj)) ::
            vd)))
  case (c, St(v, va, F(ve, vf, vg, NewName(vi, vj)) :: vd)) =>
    map[config[(indexT[block], List[block]), opn],
         proposal[config[(indexT[block], List[block]),
                          opn]]](((a : config[(indexT[block], List[block]),
       opn])
                                    =>
                                   Ready[config[(indexT[block], List[block]),
         opn]](a)),
                                  tick(c,
St[(indexT[block], List[block]),
    opn](v, va,
          F[(indexT[block], List[block]), opn](ve, vf, vg, NewName(vi, vj)) ::
            vd)))
  case (c, St(v, va, F(ve, vf, vg, NewVar(vi, vj)) :: vd)) =>
    map[config[(indexT[block], List[block]), opn],
         proposal[config[(indexT[block], List[block]),
                          opn]]](((a : config[(indexT[block], List[block]),
       opn])
                                    =>
                                   Ready[config[(indexT[block], List[block]),
         opn]](a)),
                                  tick(c,
St[(indexT[block], List[block]),
    opn](v, va,
          F[(indexT[block], List[block]), opn](ve, vf, vg, NewVar(vi, vj)) ::
            vd)))
  case (c, St(v, va, F(ve, vf, vg, Augment(vi, vj, vk, vl, vm)) :: vd)) =>
    map[config[(indexT[block], List[block]), opn],
         proposal[config[(indexT[block], List[block]),
                          opn]]](((a : config[(indexT[block], List[block]),
       opn])
                                    =>
                                   Ready[config[(indexT[block], List[block]),
         opn]](a)),
                                  tick(c,
St[(indexT[block], List[block]),
    opn](v, va,
          F[(indexT[block], List[block]),
             opn](ve, vf, vg, Augment(vi, vj, vk, vl, vm)) ::
            vd)))
}

def attemptsVM(c : nat => typea,
                v : config[(indexT[block], List[block]),
                            opn]) : List[outcome[config[(indexT[block],
                  List[block]),
                 opn]]]
  =
  map[proposal[config[(indexT[block], List[block]), opn]],
       outcome[config[(indexT[block], List[block]),
                       opn]]](((a : proposal[config[(indexT[block],
              List[block]),
             opn]])
                                 =>
                                decide[config[(indexT[block], List[block]),
       opn]](c, a)),
                               proposeVM(c, v))

def runStack(c : nat => typea,
              x1 : List[(nat, outcome[config[(indexT[block], List[block]),
      opn]])],
              acc : List[outcome[(List[typea],
                                   (List[(List[typea], (typea, (expr, expr)))],
                                     (nat => List[typea],
                                       nat =>
 dB)))]]) : List[outcome[(List[typea],
                           (List[(List[typea], (typea, (expr, expr)))],
                             (nat => List[typea], nat => dB)))]]
  =
  (c, x1, acc) match {
  case (c, Nil, acc) =>
    rev[outcome[(List[typea],
                  (List[(List[typea], (typea, (expr, expr)))],
                    (nat => List[typea], nat => dB)))]](acc)
  case (c, (n, Rejected(r)) :: cs, acc) =>
    runStack(c, cs,
              Rejected[(List[typea],
                         (List[(List[typea], (typea, (expr, expr)))],
                           (nat => List[typea], nat => dB)))](r) ::
                acc)
  case (c, (n, Success(St(z, q, gs))) :: cs, acc) =>
    (equal_nata(n, zero_nata) match {
      case true => runStack(c, cs,
                             Rejected[(List[typea],
(List[(List[typea], (typea, (expr, expr)))],
  (nat => List[typea], nat => dB)))](DepthExceeded()) ::
                               acc)
      case false => (nulla[frame[(indexT[block], List[block]), opn]](gs) match {
                      case true => runStack(c, cs, terminal(c, z, q) :: acc)
                      case false => runStack(c,
      map[outcome[config[(indexT[block], List[block]), opn]],
           (nat, outcome[config[(indexT[block], List[block]),
                                 opn]])](((a : outcome[config[(indexT[block],
                        List[block]),
                       opn]])
    =>
   (minus_nata(n, one_nata), a)),
  alternatives[config[(indexT[block], List[block]),
                       opn]](attemptsVM(c,
 St[(indexT[block], List[block]), opn](z, q, gs)))) ++
        cs,
      acc)
                      })
      })
}

def tryClause[A](c : nat => typea, d : A, l : List[typea], a : expr,
                  za : List[typea],
                  q : List[(List[typea], (typea, (expr, expr)))],
                  gs : List[frame[A, goal]],
                  x7 : closure) : proposal[config[A, goal]]
  =
  (c, d, l, a, za, q, gs, x7) match {
  case (c, d, l, a, za, q, gs, Cl(p, x, h, b, z)) =>
    {
      val w = extend(za, l, x) : (List[typea])
      val f = alloc(za, l, x, z) : (List[bindingD])
      val r =
        constrain(c, w, q, l, Atom(zero_nata), a,
                   render(size_list[typea](l), f,
                           h)) : (List[(List[typea], (typea, (expr, expr)))]);
      CheckPool[config[A, goal]](w, r,
                                  St[A, goal](w, r,
       F[A, goal](d, l, f, b) :: gs))
    }
}

def propose(c : nat => typea,
             x1 : config[List[closure],
                          goal]) : List[proposal[config[List[closure], goal]]]
  =
  (c, x1) match {
  case (c, St(z, q, F(d, l, e, Eq(t, a, b)) :: gs)) =>
    {
      val r =
        constrain(c, z, q, l, t, render(size_list[typea](l), e, a),
                   render(size_list[typea](l), e,
                           b)) : (List[(List[typea], (typea, (expr, expr)))]);
      List(CheckPool[config[List[closure],
                             goal]](z, r, St[List[closure], goal](z, r, gs)))
    }
  case (c, St(z, q, F(d, l, e, Call(p, t)) :: gs)) =>
    map_filter[closure,
                proposal[config[List[closure],
                                 goal]]](((x : closure) =>
   (equal_nata(predOf(x), p) match {
     case true => Some[proposal[config[List[closure],
goal]]](tryClause[List[closure]](c, d, l, render(size_list[typea](l), e, t), z,
                                  q, gs, x))
     case false => None })),
  d)
  case (c, St(z, q, F(d, l, e, Dyn(t)) :: gs)) =>
    map[closure,
         proposal[config[List[closure],
                          goal]]](((a : closure) =>
                                    tryClause[List[closure]](c, d, l,
                      render(size_list[typea](l), e, t), z, q, gs, a)),
                                   d)
  case (c, St(v, va, Nil)) =>
    map[config[List[closure], goal],
         proposal[config[List[closure],
                          goal]]](((a : config[List[closure], goal]) =>
                                    Ready[config[List[closure], goal]](a)),
                                   step(c, St[List[closure], goal](v, va, Nil)))
  case (c, St(v, va, F(ve, vf, vg, Done()) :: vd)) =>
    map[config[List[closure], goal],
         proposal[config[List[closure],
                          goal]]](((a : config[List[closure], goal]) =>
                                    Ready[config[List[closure], goal]](a)),
                                   step(c,
 St[List[closure],
     goal](v, va, F[List[closure], goal](ve, vf, vg, Done()) :: vd)))
  case (c, St(v, va, F(ve, vf, vg, Both(vi, vj)) :: vd)) =>
    map[config[List[closure], goal],
         proposal[config[List[closure],
                          goal]]](((a : config[List[closure], goal]) =>
                                    Ready[config[List[closure], goal]](a)),
                                   step(c,
 St[List[closure],
     goal](v, va, F[List[closure], goal](ve, vf, vg, Both(vi, vj)) :: vd)))
  case (c, St(v, va, F(ve, vf, vg, Either(vi, vj)) :: vd)) =>
    map[config[List[closure], goal],
         proposal[config[List[closure],
                          goal]]](((a : config[List[closure], goal]) =>
                                    Ready[config[List[closure], goal]](a)),
                                   step(c,
 St[List[closure],
     goal](v, va, F[List[closure], goal](ve, vf, vg, Either(vi, vj)) :: vd)))
  case (c, St(v, va, F(ve, vf, vg, AllG(vi, vj)) :: vd)) =>
    map[config[List[closure], goal],
         proposal[config[List[closure],
                          goal]]](((a : config[List[closure], goal]) =>
                                    Ready[config[List[closure], goal]](a)),
                                   step(c,
 St[List[closure],
     goal](v, va, F[List[closure], goal](ve, vf, vg, AllG(vi, vj)) :: vd)))
  case (c, St(v, va, F(ve, vf, vg, ExG(vi, vj)) :: vd)) =>
    map[config[List[closure], goal],
         proposal[config[List[closure],
                          goal]]](((a : config[List[closure], goal]) =>
                                    Ready[config[List[closure], goal]](a)),
                                   step(c,
 St[List[closure],
     goal](v, va, F[List[closure], goal](ve, vf, vg, ExG(vi, vj)) :: vd)))
  case (c, St(v, va, F(ve, vf, vg, Local(vi, vj, vk, vl, vm)) :: vd)) =>
    map[config[List[closure], goal],
         proposal[config[List[closure],
                          goal]]](((a : config[List[closure], goal]) =>
                                    Ready[config[List[closure], goal]](a)),
                                   step(c,
 St[List[closure],
     goal](v, va,
            F[List[closure], goal](ve, vf, vg, Local(vi, vj, vk, vl, vm)) ::
              vd)))
}

def initial(p : List[clause], x : List[typea],
             a : goal) : config[List[closure], goal]
  =
  St[List[closure],
      goal](x, Nil,
             List(F[List[closure],
                     goal](map[clause,
                                closure](((aa : clause) => closeRule(aa)), p),
                            Nil, alloc(Nil, Nil, x, Nil), a)))

def reportWam(n : nat, c : nat => typea, p : List[clause], x : List[typea],
               g : goal) : List[outcome[(List[typea],
  (List[(List[typea], (typea, (expr, expr)))],
    (nat => List[typea], nat => dB)))]]
  =
  (typecheck(c, p, x, g) match {
    case true => runStack(c, List((n, Success[config[(indexT[block],
               List[block]),
              opn]](boot[(indexT[block],
                           List[block])](link(map[clause,
           closure](((a : clause) => closeRule(a)), p)),
  x, g)))),
                           Nil)
    case false => List(Rejected[(List[typea],
                                  (List[(List[typea], (typea, (expr, expr)))],
                                    (nat => List[typea],
                                      nat => dB)))](IllTyped()))
    })

def executeNaive(n : nat, c : nat => typea, p : List[clause], x : List[typea],
                  g : goal) : List[(List[typea],
                                     (List[(List[typea],
     (typea, (expr, expr)))],
                                       (nat => List[typea], nat => dB)))]
  =
  (typecheck(c, p, x, g) match { case true => naive(n, c, initial(p, x, g))
    case false => Nil })

def attempts(c : nat => typea,
              s : config[List[closure],
                          goal]) : List[outcome[config[List[closure], goal]]]
  =
  map[proposal[config[List[closure], goal]],
       outcome[config[List[closure],
                       goal]]](((a : proposal[config[List[closure], goal]]) =>
                                 decide[config[List[closure], goal]](c, a)),
                                propose(c, s))

def reportNaive(n : nat, c : nat => typea, p : List[clause], x : List[typea],
                 g : goal) : List[outcome[(List[typea],
    (List[(List[typea], (typea, (expr, expr)))],
      (nat => List[typea], nat => dB)))]]
  =
  (typecheck(c, p, x, g) match {
    case true => scana[List[closure],
                        goal](((a : nat => typea) =>
                                (b : config[List[closure], goal]) =>
                                attempts(a, b)),
                               c, n,
                               Success[config[List[closure],
       goal]](initial(p, x, g)))
    case false => List(Rejected[(List[typea],
                                  (List[(List[typea], (typea, (expr, expr)))],
                                    (nat => List[typea],
                                      nat => dB)))](IllTyped()))
    })

} /* object LP */
