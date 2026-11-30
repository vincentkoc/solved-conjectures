import Green51SparseSeedPadding

/-! # A finite upper dimension bound at all power-of-two cardinalities -/

open scoped Pointwise

open Finset Green53BasisHoles Green51ExponentialDensityRate
namespace Green51BirthdayFlatBound
open scoped Classical

theorem all_cardinality_budgets {n e Q : ℕ} (positive : 0<Q) (size : e≤n) :
    let k := flat_cutoff Q n
    Green51.guaranteedMaxCosetDim n ((2:ℝ)^e/2^n)≤(2*e-n)+k+density_bits Q k+2 := by
  let k := flat_cutoff Q n
  let d := density_bits Q k
  let u := 2*e-n
  let l := d+u+2
  change _ ≤ u+k+d+2
  by_cases long : l+d≤n
  · let N := n-l
    let m := (N-d)/2
    have total : N+l=n := by dsimp [N];omega
    have pay : 2*m+d≤N := by dsimp [m,N];omega
    have len : N≤n := Nat.sub_le ..
    obtain ⟨A,card,small⟩ := image_seed positive pay (cutoff_power Q len)
    have den : e≤ m+l := by dsimp [m,N,l,u] at *;omega
    have bound := padded_seed (l:=l) card small den
    rw [total] at bound
    exact bound.trans (by dsimp [l];omega)
  · have cap : e≤u+k+d+2 := by dsimp [l,u] at *;omega
    exact (coordinate_seed size).trans cap

end Green51BirthdayFlatBound

#print axioms Green51BirthdayFlatBound.all_cardinality_budgets
