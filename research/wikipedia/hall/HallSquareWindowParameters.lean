import HallSquareWindowBound

/-! Exact parameters for the small nonzero gaps in a square window. -/
namespace Hall.NearSquareGaps

theorem gap_of_parameter (a u k : ℤ) (hk : 2*a*k=3*u^2) :
    (a^3+3*a*u+k)^2-(a^2+2*u)^3=u^3+k^2 := by
  linear_combination (a^2+3*u)*hk

theorem small_gap_parameter (a b y : ℤ) (ha : 4 ≤ a) (hb : 100*|b|^3 ≤ a^2)
    (hd : 100*|y^2-(a^2+b)^3| ≤ a^2) :
    ∃ u k : ℤ, b=2*u ∧ 2*a*k=3*u^2 ∧ |y|=a^3+3*a*u+k ∧
      y^2-(a^2+b)^3=u^3+k^2 ∧
      27*(y^2-(a^2+b)^3-k^2)^2=8*a^3*k^3 := by
  obtain ⟨eq,_,_⟩ := small_gap_forces a b y ha hb hd
  unfold numerator at eq
  let u := b/2
  have even : b=2*u := by
    by_contra hn
    have odd : b=2*u+1 := by dsimp [u] at *; omega
    rw [odd] at eq
    ring_nf at eq
    omega
  let k := |y|-a^3-3*a*u
  have hk : 2*a*k=3*u^2 := by
    rw [even] at eq
    dsimp [k]
    linarith only [eq]
  have hy : |y|=a^3+3*a*u+k := by dsimp [k]; ring
  have gap := gap_of_parameter a u k hk
  rw [← hy,sq_abs,← even] at gap
  refine ⟨u,k,even,hk,hy,gap,?_⟩
  rw [gap,add_sub_cancel_right]
  calc
    27*(u^3)^2 = (3*u^2)^3 := by ring
    _ = (2*a*k)^3 := by rw [hk]
    _ = 8*a^3*k^3 := by ring

theorem level_family (k t : ℤ) :
    let a := 6*k*t^2
    let u := 2*k*t
    2*a*k=3*u^2 ∧ (a^3+3*a*u+k)^2-(a^2+2*u)^3=8*k^3*t^3+k^2 := by
  dsimp
  constructor <;> ring

#print axioms Hall.NearSquareGaps.gap_of_parameter
#print axioms Hall.NearSquareGaps.small_gap_parameter
#print axioms Hall.NearSquareGaps.level_family
end Hall.NearSquareGaps
