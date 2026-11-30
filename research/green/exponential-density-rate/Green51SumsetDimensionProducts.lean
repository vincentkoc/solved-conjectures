import Green51BinaryProductWitness

/-! # Subadditivity of the unrestricted maximum guaranteed coset dimension -/

open scoped Pointwise

open Finset Green53BasisHoles Green51DensityRadiusBound
namespace Green51ExponentialDensityRate
open scoped Classical
local notation "F" => ZMod 2

theorem finite_bound {n : ℕ} {α : ℝ} (A : Finset (Cube n)) (enough : α≤(A.dens:ℝ)) :
    Green51.guaranteedMaxCosetDim n α ≤ maxCosetDim F (Cube n) (↑(A+A):Set _) :=
  Nat.sInf_le ⟨A,enough,rfl⟩

theorem monotone_density {n : ℕ} {α β : ℝ} (ab : α≤β) (unit : β≤1) :
    Green51.guaranteedMaxCosetDim n α≤Green51.guaranteedMaxCosetDim n β := by
  obtain ⟨A,den,eqn⟩ := attained n unit
  exact (finite_bound A (ab.trans den)).trans_eq eqn

theorem product_bound {m n : ℕ} {α β : ℝ} (a : 0≤α) (b : 0≤β) (sa : α≤1) (sb : β≤1) :
    Green51.guaranteedMaxCosetDim (m+n) (α*β)≤
      Green51.guaranteedMaxCosetDim m α+Green51.guaranteedMaxCosetDim n β := by
  obtain ⟨A,ha,ea⟩ := attained m sa
  obtain ⟨B,hb,eb⟩ := attained n sb
  obtain ⟨C,density,cap⟩ := product_witness A B
  exact ((finite_bound C ((mul_le_mul ha hb b (a.trans ha)).trans_eq density.symm)).trans cap).trans_eq (congrArg₂ (·+·) ea eb)

theorem dimension_bound (n : ℕ) {α : ℝ} (h : α≤1) : Green51.guaranteedMaxCosetDim n α≤n := by
  obtain ⟨A,_,dim⟩ := attained n h
  rw [←dim]
  have le := maxCosetDim_mono F (Cube n) (Set.subset_univ (↑(A+A):Set _))
  simpa [maxCosetDim_univ,Cube,Module.finrank_fin_fun] using le

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.finite_bound
#print axioms Green51ExponentialDensityRate.monotone_density
#print axioms Green51ExponentialDensityRate.product_bound
#print axioms Green51ExponentialDensityRate.dimension_bound
