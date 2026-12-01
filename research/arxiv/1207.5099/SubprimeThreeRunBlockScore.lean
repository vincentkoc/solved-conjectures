import SubprimeThreeRunShape

/-! Multiply each fixed averaging run once when checking a six-divisor signature. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

def product (m n : Scaled) : Scaled :=
  ⟨m.a*n.a+m.b*n.c,m.a*n.b+m.b*n.e,m.c*n.a+m.e*n.c,m.c*n.b+m.e*n.e,
    m.last*n.last,m.den*n.den⟩

theorem scaled_append (u v : List ℕ) : scaled (u++v) = product (scaled u) (scaled v) := by
  induction u with
  | nil => simp [scaled,product]
  | cons d u ih =>
    simp only [List.cons_append,scaled,ih,Scaled.push,product]
    congr 1 <;> ring

def nodePair (p q : ℕ) : Scaled :=
  let x := unitNum p
  let y := unitNum q
  let u := unitDen p
  let v := unitDen q
  ⟨v*x,v*x,y*x,y*(u+x),y*x,v*u⟩

theorem scaled_nodes (p q : ℕ) : scaled [q,p] = nodePair p q := by
  simp [scaled,Scaled.push,nodePair]

def averages (n : ℕ) := scaled (List.replicate n 2)

theorem scaled_run (d : Divisors) (n : ℕ) (i j : Slot) :
    scaled ((runSlots n i j).map (entry d)) = product (averages n) (nodePair (d i) (d j)) := by
  simp [runSlots,entry,averages,scaled_append,scaled_nodes]

def blockScore (A B C : Scaled) (even : Bool) (d : Divisors) : ℤ :=
  let u := product A (nodePair (d 0) (d 1))
  let v := product B (nodePair (d 2) (d 3))
  let w := product C (nodePair (d 4) (d 5))
  let m := product w (product v u)
  (m.a:ℤ)+m.e+(if even then -(m.last:ℤ) else (m.last:ℤ))-m.den

theorem block_score (a b c : ℕ) (d : Divisors) :
    evalScore (slots a b c) d = blockScore (averages a) (averages b) (averages c)
      (decide ((a+b+c+6)%2=0)) d := by
  unfold evalScore score
  simp only [List.length_map,slots_length]
  simp [slots,List.map_append,scaled_append,scaled_run,blockScore]

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.block_score
