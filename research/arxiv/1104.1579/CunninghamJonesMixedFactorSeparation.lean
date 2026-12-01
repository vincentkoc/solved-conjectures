import CunninghamJonesMixedDiscriminantModels

/-! Separation of the normalized factors, including a quadratic and cubic at the same shift. -/
namespace CunninghamChain.JonesMixedShiftFields
open Polynomial Finset
open scoped Classical
noncomputable section

theorem base_shape (H k : ℕ) : (baseAtom ℚ H k).Monic ∧ (baseAtom ℚ H k).natDegree=weight k := by
  dsimp [baseAtom,weight]
  split <;> constructor <;> first | monicity <;> decide | compute_degree!

theorem base_irreducible (H k : ℕ) : Irreducible (baseAtom ℚ H k) := by
  have shape := base_shape H k
  by_cases even : k%2=0
  · apply Polynomial.irreducible_of_degree_eq_one
    rw [degree_eq_natDegree shape.1.ne_zero,shape.2];simp [weight,even]
  · have deg : (baseAtom ℚ H k).natDegree=2 := by simpa [weight,even] using shape.2
    apply (shape.1.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro x root
    have eq := (mem_roots shape.1.ne_zero).mp root
    change (baseAtom ℚ H k).eval x=0 at eq
    simp [baseAtom,even] at eq
    have pos : (0:ℚ)<(scale H k:ℚ) := by unfold scale;positivity
    nlinarith only [eq,sq_nonneg (x+176*(scale H k:ℚ)),sq_pos_of_pos pos]

theorem base_zero (H k : ℕ) : (baseAtom ℚ H k).eval 0≠0 := by
  have nz : scale H k≠0 := (pow_ne_zero _ (by decide : (4:ℕ)≠0))
  by_cases even : k%2=0 <;> simp [baseAtom,even,nz]

theorem base_injective {H k j : ℕ} (kh : k/2≤H) (jh : j/2≤H)
    (eq : baseAtom ℚ H k=baseAtom ℚ H j) : k=j := by
  have deg : weight k=weight j := (base_shape H k).2.symm.trans ((congrArg natDegree eq).trans (base_shape H j).2)
  have c := congrArg (fun p : ℚ[X] => p.eval 0) eq
  have sc : scale H k=scale H j := by
    by_cases kp : k%2=0 <;> by_cases jp : j%2=0 <;> simp [weight,kp,jp] at deg
    · simpa [baseAtom,kp,jp] using c
    · simp [baseAtom,kp,jp] at c
      exact c
  have power : H-k/2=H-j/2 := Nat.pow_right_injective (by decide : 2≤4) sc
  by_cases kp : k%2=0 <;> by_cases jp : j%2=0 <;> simp [weight,kp,jp] at deg <;> omega

theorem base_coprime {H k j : ℕ} (kh : k/2≤H) (jh : j/2≤H) (ne : k≠j) :
    IsCoprime (baseAtom ℚ H k) (baseAtom ℚ H j) := by
  rcases (base_irreducible H k).isCoprime_or_dvd (baseAtom ℚ H j) with h|dv
  · exact h
  · exact (ne (base_injective kh jh (eq_of_monic_of_associated (base_shape H k).1 (base_shape H j).1
      (associated_of_dvd_dvd dv ((base_irreducible H k).dvd_symm (base_irreducible H j) dv))))).elim

#print axioms base_irreducible
#print axioms base_coprime
end
end CunninghamChain.JonesMixedShiftFields
