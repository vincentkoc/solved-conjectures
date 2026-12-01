import CunninghamJonesTruncatedReciprocalRoot

/-! Reflect the integral square-root truncation to cancel the high coefficients of the original polynomial. -/
namespace CunninghamChain.JonesEffectiveSquareGaps
open Polynomial Finset
noncomputable section

def quarter (p : ℤ[X]) (m n : ℕ) := p.coeff (2*m-(n+1))/4
def rootPart (p : ℤ[X]) (m : ℕ) := reflect m (reciprocalRoot (quarter p m) m)

theorem reflected_shape (p : ℤ[X]) {m : ℕ} (pos : 0 < m) :
    (rootPart p m).natDegree=m ∧ (rootPart p m).Monic := by
  have cap := natDegree_reflect_le (N:=m) (p:=reciprocalRoot (quarter p m) m)
  rw [max_eq_left (reciprocal_degree _ pos)] at cap
  have lc : (rootPart p m).coeff m=1 := by
    rw [rootPart,coeff_reflect,revAt_le le_rfl,Nat.sub_self]
    exact (reciprocal_coeff ..).1
  have deg := natDegree_eq_of_le_of_coeff_ne_zero cap (show (rootPart p m).coeff m≠0 by omega)
  change (rootPart p m).natDegree=m at deg
  exact ⟨deg,by change (rootPart p m).coeff (rootPart p m).natDegree=1; rwa [deg]⟩

theorem remainder_degree (p : ℤ[X]) {m : ℕ} (pos : 0 < m) (deg : p.natDegree=2*m)
    (mon : p.Monic) (four : ∀ i < 2*m, 4∣p.coeff i) :
    (p-(rootPart p m)^2).natDegree < m := by
  let a := quarter p m
  let r := reciprocalRoot a m
  have shape := reflected_shape p pos
  have sqdeg : ((rootPart p m)^2).natDegree=2*m := by rw [natDegree_pow,shape.1]
  have reflected : (rootPart p m)^2=reflect (2*m) (r*r) := by
    rw [two_mul,reflect_mul r r (reciprocal_degree a pos) (reciprocal_degree a pos),pow_two]
    rfl
  apply lt_of_not_ge
  intro high
  let k := (p-(rootPart p m)^2).natDegree
  have nz : p-(rootPart p m)^2≠0 := by intro z;rw [z,natDegree_zero] at high;omega
  have cap : k≤2*m := (natDegree_sub_le ..).trans (by rw [deg,sqdeg,max_self])
  have same : p.coeff k=((rootPart p m)^2).coeff k := by
    by_cases top : k=2*m
    · rw [top,←deg]
      change p.leadingCoeff=_
      rw [show p.leadingCoeff=1 from mon,deg,←sqdeg]
      exact (shape.2.pow 2).symm
    · have low : k<2*m := by omega
      let i := 2*m-k-1
      have index : 2*m-k=i+1 := by dsimp [i];omega
      have below : i < m := by change m≤k at high;dsimp [i];omega
      rw [reflected,coeff_reflect,revAt_le cap,index,←sq,reciprocal_matches a i below]
      change p.coeff k=4*(p.coeff (2*m-(i+1))/4)
      rw [show 2*m-(i+1)=k by omega,Int.mul_ediv_cancel' (four k low)]
  exact (leadingCoeff_ne_zero.mpr nz) (show (p-(rootPart p m)^2).coeff k=0 by rw [coeff_sub,same,sub_self])

theorem root_coeff_bound (p : ℤ[X]) {m B : ℕ} (pos : 0 < m) (big : m+1≤B)
    (growth : ∀ i ≤ 2*m, (p.coeff (2*m-i)).natAbs≤B^i) (k : ℕ) :
    ((rootPart p m).coeff k).natAbs ≤ 2*B^(2*m) := by
  by_cases hk : k ≤ m
  · rw [rootPart,coeff_reflect,revAt_le hk]
    cases h : m-k with
    | zero =>
      rw [(reciprocal_coeff ..).1]
      have one := Nat.one_le_pow (2*m) B (by omega)
      simp only [Int.natAbs_one];omega
    | succ j =>
      have low : j < m := by omega
      have raw (n : ℕ) (hn : n < m) : (quarter p m n).natAbs≤B^(n+1) := by
        apply (Int.natAbs_ediv_le_natAbs ..).trans
        exact growth _ (by omega)
      rw [(reciprocal_coeff ..).2 j low,Int.natAbs_mul]
      apply Nat.mul_le_mul_left
      exact (correction_bound big raw j low).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · have lo : (rootPart p m).natDegree<k := by rw [(reflected_shape p pos).1];omega
    rw [coeff_eq_zero_of_natDegree_lt lo]
    simp

#print axioms remainder_degree
#print axioms root_coeff_bound
end
end CunninghamChain.JonesEffectiveSquareGaps
