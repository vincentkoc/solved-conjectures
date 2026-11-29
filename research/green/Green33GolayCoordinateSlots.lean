import Green33GolayProjectivePatterns

/-! Short sums in five ternary coordinates determine six projective slots:
one for each possible zero coordinate and one for full support. -/
namespace Green33GolayAffine
open Finset
open scoped Pointwise

def units : Finset V := univ.biUnion fun i : Fin 5 => {unit i,-unit i}

def slot (v : V) : Fin 6 :=
  if v 0=0 then 0 else if v 1=0 then 1 else if v 2=0 then 2 else
  if v 3=0 then 3 else if v 4=0 then 4 else 5

def positive (v : V) : Bool :=
  decide ((if v 0≠0 then v 0 else if v 1≠0 then v 1 else if v 2≠0 then v 2
    else if v 3≠0 then v 3 else v 4)=1)

def key (v : V) : Fin 6 × Bool := (slot v,positive v)

theorem units_card : units.card=10 := by decide +kernel

set_option maxRecDepth 16384 in
theorem low_sum (z : V) (w : weight z≤2) : z∈units+units := by
  have all : ∀ z:V,weight z≤2 → z∈units+units := by decide +kernel
  exact all z w

set_option maxRecDepth 16384 in
theorem low_neighbor (v : V) (w : weight v≤3) (outside : v∉units) :
    ∃ u∈units, v+u≠0 ∧ weight (v+u)≤2 := by
  have all : ∀ v:V,weight v≤3 → v∉units → ∃ u∈units,v+u≠0 ∧ weight (v+u)≤2 := by decide +kernel
  exact all v w outside

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem coincident_keys (v w : V) (v4 : 4≤weight v) (w4 : 4≤weight w)
    (same : key v=key w) (different : v≠w) :
    (v+w≠0 ∧ weight (v+w)≤2) ∨ (v-w≠0 ∧ weight (v-w)≤2) := by
  have all : ∀ v w:V,4≤weight v → 4≤weight w → key v=key w → v≠w →
      (v+w≠0 ∧ weight (v+w)≤2) ∨ (v-w≠0 ∧ weight (v-w)≤2) := by decide +kernel
  exact all v w v4 w4 same different

set_option maxRecDepth 16384 in
theorem full_slot (v : V) (h : slot v=5) : ∀ i,v i*v i=1 := by
  have all : ∀ v:V,slot v=5 → ∀ i,v i*v i=1 := by decide +kernel
  exact all v h

set_option maxRecDepth 16384 in
theorem pattern_at (i : Fin 5) (v : V) (v4 : 4≤weight v)
    (k : key v=(i.castSucc,true)) (a : 3≤weight (v+1)) (b : 3≤weight (v-1)) :
    ∃ t,column i t=v := by
  have all : ∀ i : Fin 5, ∀ v:V,4≤weight v → key v=(i.castSucc,true) →
      3≤weight (v+1) → 3≤weight (v-1) → ∃ t,column i t=v := by decide +kernel
  exact all i v v4 k a b

set_option maxRecDepth 16384 in
theorem patterns_separate (i j : Fin 5) (a b : Fin 3) (h : i≠j) :
    column i a+column j b≠0 ∧ column i a-column j b≠0 := by
  have all : ∀ i j : Fin 5, ∀ a b : Fin 3, i≠j →
      column i a+column j b≠0 ∧ column i a-column j b≠0 := by decide +kernel
  exact all i j a b h

set_option maxRecDepth 16384 in
theorem patterns_card (c : Code) : (vectors c).card=22 := by
  have all : ∀ c : Code,(vectors c).card=22 := by decide +kernel
  exact all c

#print axioms coincident_keys
#print axioms pattern_at
end Green33GolayAffine
