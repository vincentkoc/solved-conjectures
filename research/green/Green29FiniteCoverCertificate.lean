import Green29WeightedCoverRounding

/-! An explicit finite integral-cover certificate for a uniformly covered set. -/

namespace Green29FiniteCoverCertificate

open Finset Green29WeightedCoverRounding

theorem halve {K : ℝ} (hK : 1 ≤ K) : (1-K⁻¹)^⌈K⌉₊ ≤ (2:ℝ)⁻¹ := by
  let m := ⌈K⌉₊
  have pos : 0 < K := by linarith
  have posI := inv_pos.mpr pos
  have ceil : K ≤ (m:ℝ) := Nat.le_ceil K
  have scale : 1 ≤ (m:ℝ)*K⁻¹ := (by
    simpa [div_eq_mul_inv] using (one_le_div pos).mpr ceil)
  have bern := one_add_mul_le_pow (show (-2:ℝ) ≤ K⁻¹ by linarith) m
  have big : 2 ≤ (1+K⁻¹)^m := by linarith
  have p : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have base : 0 ≤ 1-K⁻¹ := sub_nonneg.mpr p
  have cap : (1-K⁻¹)*(1+K⁻¹) ≤ 1 := by nlinarith [sq_nonneg K⁻¹]
  have prod : ((1-K⁻¹)*(1+K⁻¹))^m ≤ 1 := pow_le_one₀ (by positivity) cap
  rw [mul_pow] at prod
  have mono := mul_le_mul_of_nonneg_left big (pow_nonneg base m)
  change (1-K⁻¹)^m ≤ _
  linarith

theorem full {X J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (S : Finset X) (r : X → J → Prop) [DecidableRel r] (w : J → ℝ)
    (wn : ∀ j, 0 ≤ w j) (ws : ∑ j, w j=1) {K : ℝ} (hK : 1 ≤ K)
    (heavy : Heavy S r w K⁻¹) {b : ℕ} (small : S.card < 2^b) :
    ∃ C : Finset J, C.card ≤ ⌈K⌉₊*b ∧ ∀ x ∈ S, ∃ j ∈ C, r x j := by
  classical
  have one := inv_le_one_of_one_le₀ hK
  obtain ⟨C,card,bad⟩ := many S r w wn ws one heavy (⌈K⌉₊*b)
  rw [pow_mul] at bad
  have prob := pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr one) _) (halve hK) b
  have lt : (S.card:ℝ)*((2:ℝ)⁻¹)^b < 1 := by
    rw [inv_pow,←div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast small)
  have zero : (S.filter fun x => ∀ j ∈ C, ¬r x j).card = 0 := by
    have h := (bad.trans (mul_le_mul_of_nonneg_left prob (Nat.cast_nonneg _))).trans_lt lt
    have h' : (S.filter fun x => ∀ j ∈ C, ¬r x j).card < 1 := by exact_mod_cast h
    omega
  refine ⟨C,card,?_⟩
  intro x hx
  by_contra! none
  have inside : x ∈ S.filter (fun x => ∀ j ∈ C, ¬r x j) := mem_filter.mpr ⟨hx,none⟩
  exact (Nat.ne_of_gt (card_pos.mpr ⟨x,inside⟩)) zero

end Green29FiniteCoverCertificate

#print axioms Green29FiniteCoverCertificate.halve
#print axioms Green29FiniteCoverCertificate.full
