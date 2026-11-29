import Green51FixedSizeCriticalTails

/-! # Every point of the limiting Poisson law at uniform fixed size -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51HyperplaneAsymptotic Green51BoundaryPairs Finset Filter Real
open scoped Classical Topology
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def exactRows (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (b : ℕ) := univ.filter fun B : Finset V => (missing B).card=b

theorem adjacent_tails (b k : ℕ) :
    density (tailRows V b) k=density (exactRows V b) k+density (tailRows V (b+1)) k := by
  classical
  let R := layer (tailRows V b) k
  have eq : R.filter (fun B => (missing B).card=b)=layer (exactRows V b) k := by
    ext B
    simp only [R,layer,tailRows,exactRows,mem_filter,mem_univ,true_and]
    omega
  have rem : R.filter (fun B => (missing B).card≠b)=layer (tailRows V (b+1)) k := by
    ext B
    simp only [R,layer,tailRows,mem_filter,mem_univ,true_and]
    omega
  have ct := card_filter_add_card_filter_not (s:=R) (fun B => (missing B).card=b)
  rw [eq,rem] at ct
  unfold density
  rw [←add_div,←Nat.cast_add,ct]

theorem fixed_point_mass (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t))
    (b : ℕ) : Tendsto (fun n => density (exactRows (Half n) b) (k n))
      atTop (𝓝 ((Real.exp (-t))^b/b.factorial*Real.exp (-Real.exp (-t)))) := by
  have h := (fixed_tail_limit k center b).sub (fixed_tail_limit k center (b+1))
  have difference (x : ℝ) : poissonTail x b-poissonTail x (b+1)=x^b/b.factorial*Real.exp (-x) := by
    rw [poissonTail,poissonTail,sum_range_succ]; ring
  rw [difference] at h
  exact h.congr fun n => by linarith [adjacent_tails (V:=Half n) b (k n)]

end Green51PoissonRows

#print axioms Green51PoissonRows.exactRows
#print axioms Green51PoissonRows.adjacent_tails
#print axioms Green51PoissonRows.fixed_point_mass
