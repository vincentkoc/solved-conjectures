import Green51PermutationOrbitCoverCost
import Green51ScaledSubfieldAvoidance

/-! # when the multiplicative index saves a graph in odd degree -/

open scoped Pointwise

open Green51FibreBalance Green51FrobeniusCubicOrbit

namespace Green51PowerSubspaceCovers

theorem proper_exponent {n j g : ℕ} (pn : 0 < n) (hg : 1 < g) (gn : g ∣ n) (gj : g ∣ j) :
    ∃ a : ℕ,0 < a ∧ a < n ∧ n ∣ j*a := by
  obtain ⟨a,ha⟩ := gn
  obtain ⟨b,hb⟩ := gj
  have ap : 0 < a := by
    by_contra! z
    have : a=0 := by omega
    simp [ha,this] at pn
  refine ⟨a,ap,?_,b,?_⟩
  · have le := Nat.mul_le_mul_right a (show 2 ≤ g by omega)
    omega
  · rw [ha,hb]
    ac_rfl

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K]

theorem coprime_power {j : ℕ} (cop : j.Coprime (Fintype.card K-1)) :
    ∀ x : K,x≠0 → ∃ h : K,h≠0 ∧ h^j=x := by
  classical
  have hco : (Nat.card Kˣ).Coprime j := by rw [Nat.card_eq_fintype_card,Fintype.card_units];exact cop.symm
  intro x nx
  obtain ⟨h,eq⟩ := hco.pow_left_bijective.surjective (Units.mk0 x nx)
  exact ⟨(h:K),h.ne_zero,congrArg Units.val eq⟩

theorem noncoprime_line {j : ℕ} (cop : ¬ j.Coprime (Fintype.card K-1)) :
    ∃ U : Submodule F K,Module.finrank F U=1 ∧ ∀ h : K,h≠0 → h^j∉U := by
  have pn := Fintype.one_lt_card (α := K)
  have gd := Nat.gcd_pos_of_pos_right j (by omega : 0 < Fintype.card K-1)
  have ne : j.gcd (Fintype.card K-1)≠1 := cop
  obtain ⟨a,pos,small,outer⟩ := proper_exponent (by omega) (by omega : 1 < j.gcd (Fintype.card K-1))
    (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have inner : Fintype.card F-1 ∣ a := by simp [F,ZMod.card]
  simpa using scaled_subfield (Algebra.ofId F K) pos small inner outer

theorem shave_iff {m : ℕ} (dim : Module.finrank F K=m) (hm : 0 < m) (odd : Odd m) (e : ℕ) :
    attainable K (m-1) (e+2) ↔ ¬ (degree e).Coprime (Fintype.card K-1) := by
  constructor
  · intro yes cop
    have le := (permutation_budget dim odd _ _ (coprime_power cop)).mp yes
    omega
  · intro cop
    obtain ⟨U,dimU,clean⟩ := noncoprime_line cop
    apply (exact_budget dim odd _ _).mpr
    have rank := Submodule.finrank_quotient_add_finrank U
    rw [dimU,dim] at rank
    exact ⟨U,by omega,clean⟩

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.proper_exponent
#print axioms Green51PowerSubspaceCovers.coprime_power
#print axioms Green51PowerSubspaceCovers.noncoprime_line
#print axioms Green51PowerSubspaceCovers.shave_iff
