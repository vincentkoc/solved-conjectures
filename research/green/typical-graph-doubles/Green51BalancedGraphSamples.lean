import Green51GraphDoubleMeanSquare

/-! # A finite concentration inequality for the density of graph doubles -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51TypicalGraphDoubles
open scoped Classical Pointwise
variable {V X Y : Type*} [Fintype V] [AddCommGroup V] [DecidableEq V]
  [Fintype X] [AddCommGroup X] [Module (ZMod 2) X]
  [Fintype Y] [AddCommGroup Y] [Module (ZMod 2) Y] [DecidableEq Y]

noncomputable def density (e : V ≃ X×Y) (f : X → Y) : ℝ :=
  ((sample e f+sample e f).card:ℝ)/((Fintype.card X:ℝ)*Fintype.card Y)

noncomputable def mean_density (s q : ℕ) : ℝ := mean_total s q/((s:ℝ)*q)

noncomputable def distant (e : V ≃ X×Y) (z ε : ℝ) : Finset (X → Y) :=
  univ.filter fun f => ε≤|density e f-z|

theorem density_tail (E : V ≃+ X×Y) (hq : 2≤Fintype.card Y) {ε : ℝ} (he : 0≤ε) :
    (Fintype.card Y:ℝ)*ε^2*(distant E.toEquiv (mean_density (Fintype.card X) (Fintype.card Y)) ε).card
      ≤ (Fintype.card Y:ℝ)^Fintype.card X := by
  classical
  let s : ℝ := Fintype.card X
  let q : ℝ := Fintype.card Y
  let W : ℝ := (Fintype.card Y:ℝ)^Fintype.card X
  let B := distant E.toEquiv (mean_density (Fintype.card X) (Fintype.card Y)) ε
  let c := mean_total (Fintype.card X) (Fintype.card Y)
  let v := fun f : X → Y => ((sample E.toEquiv f+sample E.toEquiv f).card:ℝ)-c
  have sp : 0< s := by dsimp [s];exact_mod_cast Fintype.card_pos
  have qp : 0<q := by dsimp [q]; positivity
  have loss (f : X → Y) (hb : f∈B) : (ε*(s*q))^2 ≤ (v f)^2 := by
    have h := (mem_filter.mp hb).2
    change ε≤|((sample E.toEquiv f+sample E.toEquiv f).card:ℝ)/(s*q)-c/(s*q)| at h
    rw [←sub_div,abs_div,abs_of_pos (mul_pos sp qp),le_div_iff₀ (mul_pos sp qp)] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (mul_nonneg he (mul_nonneg sp.le qp.le)) h 2
  have bound : (B.card:ℝ)*(ε*(s*q))^2 ≤ W*s^2*q := calc
    _ = ∑ _f ∈ B, (ε*(s*q))^2 := by simp
    _ ≤ ∑ f ∈ B, (v f)^2 := sum_le_sum loss
    _ ≤ ∑ f : X → Y, (v f)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := total_deviation E hq
  change q*ε^2*(B.card:ℝ)≤W
  apply le_of_mul_le_mul_left (a:=s^2*q) _ (mul_pos (sq_pos_of_pos sp) qp)
  nlinarith only [bound]

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.density
#print axioms Green51TypicalGraphDoubles.mean_density
#print axioms Green51TypicalGraphDoubles.distant
#print axioms Green51TypicalGraphDoubles.density_tail
