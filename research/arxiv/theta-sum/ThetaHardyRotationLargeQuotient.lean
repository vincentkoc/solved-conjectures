import ThetaHardyRotationQuotients

/-! Three quotients above the cubic-root cutoff would already exceed the entire product budget. -/
namespace Arxiv.«2501.03234».ThetaHardyRotationLargeQuotient
open ThetaHardyRotationQuotients

def high (T : ℕ) (ks : List ℕ) := ks.filter fun k => decide (T<k)

lemma product (T : ℕ) (ks : List ℕ) (p : ∀ k∈ks,0<k) : T^(high T ks).length≤ks.prod := by
  induction ks with
  | nil => simp [high]
  | cons a as ih =>
    have a0 := p a (by simp)
    have h := ih (fun k hk => p k (by simp [hk]))
    by_cases big : T<a
    · simpa [high,big,pow_succ,mul_comm] using (Nat.mul_le_mul big.le h)
    · simp only [high,List.filter_cons,decide_eq_true_eq,if_neg big,List.prod_cons]
      exact h.trans (Nat.le_mul_of_pos_left _ a0)

lemma sum (T A : ℕ) (ks : List ℕ) (u : ∀ k∈ks,k≤A) :
    ks.sum≤T*ks.length+A*(high T ks).length := by
  induction ks with
  | nil => simp [high]
  | cons a as ih =>
    have h := ih (fun k hk => u k (by simp [hk]))
    have b := u a (by simp)
    by_cases big : T<a
    · simp [high,big,Nat.mul_succ] at h ⊢;omega
    · simp [high,big,Nat.mul_succ] at h ⊢;omega

theorem two (T A N : ℕ) (hc : N<T^3) (ks : List ℕ)
    (p : ∀ k∈ks,0<k) (u : ∀ k∈ks,k≤A) (v : ks.prod≤N) :
    ks.sum≤T*ks.length+2*A := by
  have t : 0<T := Nat.pos_of_ne_zero (by rintro rfl;simp at hc)
  have len : (high T ks).length≤2 := by
    by_contra! h
    have pow := Nat.pow_le_pow_right t (show 3≤(high T ks).length by omega)
    exact hc.not_ge ((pow.trans (product T ks p)).trans v)
  exact (sum T A ks u).trans (Nat.add_le_add_left ((Nat.mul_le_mul_left A len).trans_eq (Nat.mul_comm ..)) _)

end Arxiv.«2501.03234».ThetaHardyRotationLargeQuotient
#print axioms Arxiv.«2501.03234».ThetaHardyRotationLargeQuotient.two
