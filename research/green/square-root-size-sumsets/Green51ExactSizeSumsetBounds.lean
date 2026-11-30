import Green51DyadicBudgetEnvelope
import Green51PolynomialDensityWitnesses

/-! # Obstructions for every prescribed integer cardinality -/

open scoped Pointwise

open Finset Green53BasisHoles Green51ExponentialDensityRate
namespace Green51BirthdayFlatBound
open scoped Classical

theorem cardinality_dimension {n m : ℕ} (hn : 0<n) (hm : m≤2^n) :
    Green51.guaranteedMaxCosetDim n ((m:ℝ)/2^n)≤(2*Nat.clog 2 m-n)+overhead n := by
  let e := Nat.clog 2 m
  have he : e≤n := (Nat.clog_le_iff_le_pow (by decide)).2 hm
  have power : (m:ℝ)≤(2:ℝ)^e := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) m
  have upper : (2:ℝ)^e/2^n≤1 := by
    apply (div_le_one (by positivity)).2
    gcongr <;> norm_num
  exact (monotone_density (div_le_div_of_nonneg_right power (by positivity)) upper).trans (finite_dimension hn he)

theorem exact_size {n m : ℕ} (hn : 0<n) (hm : m≤2^n) :
    ∃ A : Finset (Cube n), A.card=m ∧
      maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set _)≤(2*Nat.clog 2 m-n)+overhead n := by
  classical
  have le : (m:ℝ)/2^n≤1 := (div_le_one (by positivity)).2 (by exact_mod_cast hm)
  obtain ⟨B,den,maximal⟩ := Green51DensityRadiusBound.attained n le
  rw [nnratCast_dens] at den
  simp only [Cube,Fintype.card_pi,Fintype.card_fin,ZMod.card,Finset.prod_const,card_univ,Nat.cast_pow,Nat.cast_ofNat] at den
  have enough : m≤B.card := by
    exact_mod_cast ((div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<2^n)).1 den)
  obtain ⟨A,sub,card⟩ := Finset.exists_subset_card_eq enough
  have incl : (↑(A+A):Set (Cube n))⊆ ↑(B+B) := Finset.add_subset_add sub sub
  exact ⟨A,card,(maxCosetDim_mono (ZMod 2) (Cube n) incl).trans (maximal.le.trans (cardinality_dimension hn hm))⟩

end Green51BirthdayFlatBound

#print axioms Green51BirthdayFlatBound.cardinality_dimension
#print axioms Green51BirthdayFlatBound.exact_size
