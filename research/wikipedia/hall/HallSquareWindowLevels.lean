import HallSquareWindowParameters

/-! A divisibility test and a finite set of levels for the Hall gap. -/
namespace Hall.NearSquareGaps

private theorem parameter_size (a u k : ℤ) (ha : 4 ≤ a) (hw : 100*|2*u|^3 ≤ a^2)
    (hk : 2*a*k=3*u^2) : 0 ≤ k ∧ k ≤ |u| ∧ 2*k^2 ≤ |u|^3 := by
  have h := offset_le a (2*u) ha hw
  rw [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)] at h
  have hu := abs_nonneg u
  have hp : 0 < a := by omega
  have hsq := sq_abs u
  have pos : 0 ≤ k := by
    by_contra! neg
    nlinarith [mul_neg_of_pos_of_neg hp neg,sq_nonneg u]
  have ku : k ≤ |u| := by
    by_contra! gt
    nlinarith [mul_pos hp (sub_pos.mpr gt),mul_nonneg hu (show 0 ≤ a-2*|u| by omega)]
  refine ⟨pos,ku,?_⟩
  by_cases two : 2 ≤ |u|
  · nlinarith [pow_le_pow_left₀ pos ku 2, mul_nonneg (sq_nonneg |u|) (sub_nonneg.mpr two)]
  · have ku0 : k=0 := by
      by_contra hn
      have h1 : 1 ≤ k := by omega
      have u1 : |u|=1 := by omega
      rw [u1] at hsq
      nlinarith [mul_nonneg (show 0 ≤ a by omega) (sub_nonneg.mpr h1)]
    rw [ku0]
    simp

theorem small_gap_exists_iff (a b : ℤ) (ha : 4 ≤ a) (hw : 100*|b|^3 ≤ a^2) :
    (∃ y : ℤ, 100*|y^2-(a^2+b)^3| ≤ a^2) ↔ 8*a ∣ 3*b^2 := by
  constructor
  · rintro ⟨y,hd⟩
    obtain ⟨u,k,rfl,hk,_⟩ := small_gap_parameter a b y ha hw hd
    exact ⟨k,by linear_combination -4*hk⟩
  · rintro ⟨k,hk⟩
    let u := b/2
    have even : b=2*u := by
      by_contra hn
      have odd : b=2*u+1 := by dsimp [u] at *; omega
      rw [odd] at hk
      ring_nf at hk
      omega
    rw [even] at hk hw ⊢
    have rel : 2*a*k=3*u^2 := by linarith only [hk]
    refine ⟨a^3+3*a*u+k,?_⟩
    rw [gap_of_parameter a u k rel]
    obtain ⟨_,_,hsmall⟩ := parameter_size a u k ha hw rel
    have tri := abs_add_le (u^3) (k^2)
    rw [abs_pow,abs_of_nonneg (sq_nonneg k)] at tri
    rw [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)] at hw
    nlinarith [pow_nonneg (abs_nonneg u) 3]

theorem finite_levels (a b y M : ℤ) (ha : 4 ≤ a) (hw : 100*|b|^3 ≤ a^2)
    (hne : y^2 ≠ (a^2+b)^3) (hM : (y^2-(a^2+b)^3)^2 ≤ M*a^3) (onset : 10000*M ≤ a) :
    let D := y^2-(a^2+b)^3
    ∃ k : ℤ, 0 < k ∧ 2*k^3 ≤ 27*M ∧ 27*(D-k^2)^2=8*a^3*k^3 := by
  let D := y^2-(a^2+b)^3
  change D^2 ≤ M*a^3 at hM
  have apos : 0 < a^3 := by positivity
  have scaled : (100*|D|)^2 ≤ (a^2)^2 := by
    rw [mul_pow,sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr onset) apos.le]
  have small : 100*|D| ≤ a^2 := by
    by_contra! hl
    nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < 100*|D|+a^2 by positivity)]
  obtain ⟨u,k,even,hk,_,gap,exactEq⟩ := small_gap_parameter a b y ha hw small
  change D=u^3+k^2 at gap
  obtain ⟨pos,_,ksq⟩ := parameter_size a u k ha (even ▸ hw) hk
  have kn : k ≠ 0 := by
    rintro rfl
    have hu : u=0 := by nlinarith [sq_nonneg u]
    have d : D ≠ 0 := sub_ne_zero.mpr hne
    exact d (by simpa [hu] using gap)
  refine ⟨k,by omega,?_,exactEq⟩
  have tri := abs_sub_le D 0 (k^2)
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg k),
    show D-k^2=u^3 by omega,abs_pow] at tri
  have hs := pow_le_pow_left₀ (pow_nonneg (abs_nonneg u) 3)
    (by linarith : |u|^3 ≤ 2*|D|) 2
  rw [mul_pow,sq_abs,← pow_mul,show 3*2=2*3 by decide,pow_mul,sq_abs] at hs
  have id : (3*u^2)^3=(2*a*k)^3 := by rw [hk]
  by_contra! hfail
  nlinarith [mul_pos apos (sub_pos.mpr hfail)]

#print axioms Hall.NearSquareGaps.small_gap_exists_iff
#print axioms Hall.NearSquareGaps.finite_levels
end Hall.NearSquareGaps
