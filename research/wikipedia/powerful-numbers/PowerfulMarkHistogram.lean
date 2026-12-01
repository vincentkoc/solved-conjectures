import PowerfulSquarefreeParts

/-! The exact histogram of squarefree marks in the original count of powerful integers. -/

set_option pp.fullNames true
open Finset Real

namespace PowerfulNumbersDensity.SquarefreeLaw

theorem histogram {x : ℝ} (hx : 0 ≤ x) (E : Set ℕ)
    (powerful : ∀ a b : ℕ, (a^2*b^3).Powerful)
    (unique : ∀ {a b c d : ℕ}, 0<a → 0<c → Squarefree b → Squarefree d →
      a^2*b^3=c^2*d^3 → a=c ∧ b=d) :
    (marked x E : ℝ) = mass (rounded (√x) weight) E := by
  classical
  let N := ⌊x⌋₊
  let F (b : ℕ) := if b ∈ E ∧ Squarefree b then Icc 1 ⌊√(x/(b:ℝ)^3)⌋₊ else ∅
  let D := (range (N+1)).sigma F
  let val (z : (b : ℕ) × ℕ) := z.2^2*z.1^3
  have memD (a b : ℕ) : (⟨b,a⟩ : (j : ℕ) × ℕ) ∈ D ↔
      b ≤ N ∧ b ∈ E ∧ Squarefree b ∧ 0<a ∧ ((a^2*b^3:ℕ):ℝ) ≤ x := by
    by_cases hb : b ∈ E ∧ Squarefree b
    · simp only [D, mem_sigma, mem_range, Nat.lt_succ_iff, F, if_pos hb, mem_Icc,
        floor_membership hx (Nat.pos_of_ne_zero hb.2.ne_zero)]
      tauto
    · simp [D,F,hb]
      tauto
  have image_eq : {n : ℕ | 0<n ∧ n.Powerful ∧ (n:ℝ) ≤ x ∧ ∃ b ∈ E, HasPart n b} =
      ↑(D.image val) := by
    ext n
    simp only [Set.mem_ofPred_eq, mem_coe, mem_image]
    constructor
    · rintro ⟨_, _, hn, b, he, hb, a, ha, rfl⟩
      have hle : b ≤ a^2*b^3 := (Nat.le_self_pow (by decide : 3 ≠ 0) b).trans
        (Nat.le_mul_of_pos_left _ (pow_pos ha 2))
      have hbN : b ≤ N := Nat.le_floor ((by exact_mod_cast hle : (b:ℝ) ≤ ((a^2*b^3:ℕ):ℝ)).trans hn)
      exact ⟨⟨b,a⟩,(memD a b).2 ⟨hbN,he,hb,ha,hn⟩,rfl⟩
    · rintro ⟨⟨b,a⟩,hz,rfl⟩
      obtain ⟨_,he,hb,ha,hx'⟩ := (memD a b).1 hz
      have hb' := Nat.pos_of_ne_zero hb.ne_zero
      exact ⟨mul_pos (pow_pos ha _) (pow_pos hb' _), powerful a b, hx', b, he, hb, a, ha, rfl⟩
  have hinj : Set.InjOn val (↑D) := by
    rintro ⟨b,a⟩ h₁ ⟨d,c⟩ h₂ h
    obtain ⟨_,_,hb,ha,_⟩ := (memD a b).1 h₁
    obtain ⟨_,_,hd,hc,_⟩ := (memD c d).1 h₂
    obtain ⟨rfl,rfl⟩ := unique ha hc hb hd h
    rfl
  unfold marked mass
  rw [image_eq, Set.ncard_coe_finset, card_image_of_injOn hinj, Finset.card_sigma, Nat.cast_sum]
  rw [tsum_eq_sum (s:=range (N+1)) (fun b hb => by
    have hb' : N < b := by simpa [Nat.lt_succ_iff] using hb
    by_cases he : b ∈ E <;> simp [he,rounded_support hx hb'])]
  apply sum_congr rfl
  intro b _
  by_cases he : b ∈ E <;> by_cases hb : Squarefree b <;>
    simp [F,he,hb,rounded,weight,div_eq_mul_inv,Nat.card_Icc]

#print axioms PowerfulNumbersDensity.SquarefreeLaw.histogram

end PowerfulNumbersDensity.SquarefreeLaw
