import CunninghamJonesReflectedIntegerRoot
import CunninghamJonesEffectiveSquareGap

/-! A finite coefficient criterion excludes square specializations beyond an explicit integer. -/
namespace CunninghamChain.JonesEffectiveSquareGaps
open Polynomial Finset
noncomputable section

def rootHeight (B m : ℕ) := 2*B^(2*m)
def errorHeight (B m : ℕ) := B^(2*m)+m*(rootHeight B m)^2
def cutoff (B m : ℕ) := m*(rootHeight B m+errorHeight B m)

theorem square_coeff_bound (q : ℤ[X]) {D : ℕ} (cap : ∀ i, (q.coeff i).natAbs≤D) (k : ℕ) :
    ((q^2).coeff k).natAbs≤(k+1)*D^2 := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply (Int.natAbs_sum_le ..).trans
  have per (j : ℕ) (_ : j∈range (k+1)) : (q.coeff j*q.coeff (k-j)).natAbs≤D^2 := by
    simpa only [Int.natAbs_mul,pow_two] using Nat.mul_le_mul (cap j) (cap (k-j))
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using sum_le_sum per

theorem bounded_square_values (p : ℤ[X]) {m B : ℕ} (mp : 0 < m) (big : m+1≤B)
    (deg : p.natDegree=2*m) (mon : p.Monic) (four : ∀ k < 2*m, 4∣p.coeff k)
    (growth : ∀ i ≤ 2*m, (p.coeff (2*m-i)).natAbs≤B^i)
    (nonsquare : ¬IsSquare p) {y : ℕ} (high : cutoff B m < y) : ¬IsSquare (p.eval (y:ℤ)) := by
  let q := rootPart p m
  have bound := root_coeff_bound p mp big growth
  obtain ⟨dq,mq⟩ := reflected_shape p mp
  apply effective_gap (q:=q) (H:=rootHeight B m) (T:=errorHeight B m) mp dq mq
    (remainder_degree p mp deg mon four) (fun h => nonsquare ⟨q,by simpa [sq] using h⟩) (fun i _ => bound i)
  · intro k low
    have cf := growth (2*m-k) (by omega)
    rw [show 2*m-(2*m-k)=k by omega] at cf
    have cap := cf.trans (Nat.pow_le_pow_right (show 0<B by omega) (Nat.sub_le (2*m) k))
    have sq := square_coeff_bound q bound k
    rw [coeff_sub,sub_eq_add_neg]
    exact (Int.natAbs_add_le ..).trans (by
      rw [Int.natAbs_neg]
      exact Nat.add_le_add cap (sq.trans (Nat.mul_le_mul_right _ (by omega))))
  · exact_mod_cast high

#print axioms bounded_square_values
end
end CunninghamChain.JonesEffectiveSquareGaps
