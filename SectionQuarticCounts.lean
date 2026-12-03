import Init

namespace SectionQuarticCounts

abbrev Pair := Nat × Nat

def add (p : Nat) (x y : Pair) : Pair :=
  ((x.1 + y.1) % p, (x.2 + y.2) % p)

def mul (p ν : Nat) (x y : Pair) : Pair :=
  ((x.1*y.1 + ν*x.2*y.2) % p, (x.1*y.2 + x.2*y.1) % p)

def sextic (p ν : Nat) (x : Pair) : Pair :=
  let u := mul p ν x x
  let v := mul p ν u u
  mul p ν (add p (add p u (add p x x)) (2,0)) (add p v (1,0))

/-- Enumerate pairs in F_p[s]/(s²-ν), or its prime subfield, then add the two infinities. -/
def count (p ν : Nat) (extension : Bool) : Nat :=
  let coords := (List.range p).flatMap fun a =>
    (List.range (if extension then p else 1)).map fun b => (a,b)
  let squares := coords.map fun y => mul p ν y y
  2 + (coords.map fun x => squares.count (sextic p ν x)).sum

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem counts5 : (count 5 2 false, count 5 2 true) = (6, 30) := by decide
theorem counts7 : (count 7 3 false, count 7 3 true) = (12, 54) := by decide
theorem counts11 : (count 11 2 false, count 11 2 true) = (12, 142) := by decide

end SectionQuarticCounts

#print axioms SectionQuarticCounts.counts5
#print axioms SectionQuarticCounts.counts7
#print axioms SectionQuarticCounts.counts11
