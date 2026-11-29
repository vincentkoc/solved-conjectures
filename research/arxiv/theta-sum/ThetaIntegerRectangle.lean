import ThetaArithmeticRectangle

/-! Integer fixed-point evaluation of the rectangle with a uniform rounding bound. -/
namespace Arxiv.«2501.03234».ThetaIntegerRectangle
open Finset ThetaArithmeticRectangle ThetaNondivisibleCone
def denominator (j k : ℕ) := (2*j+1)*(2*k+1)

/-- Each denominator has one inverse, shared by all numerator cells. -/
def evaluate (p J K : ℕ) : ℤ := ∑ j∈range J,
  let u := 2*j+1
  let a := (p:ZMod u)⁻¹
  ∑ k∈range K,
    let v := 2*k+1
    let bit : ℤ := if u∣v then 0 else if ((v:ZMod u)*a).val%2=1 then 1 else -1
    bit*(p/(u*v):ℕ)

noncomputable section
def fixed (p J K : ℕ) : ℤ := ∑ j∈range J,∑ k∈range K,
  nondivSign p (2*j+1) (2*k+1)*(p/denominator j k:ℕ)

theorem evaluate_eq (p J K : ℕ) : evaluate p J K=fixed p J K := rfl

theorem rounding {p : ℕ} (hp : 0<p) (J K : ℕ) :
    |(rational p J K:ℝ)-(fixed p J K:ℝ)/p|≤(J:ℝ)*K/p := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  let g := fun j k => (nondivSign p (2*j+1) (2*k+1):ℝ)
  let error := fun j k => g j k*(1/(denominator j k:ℝ)-((p/denominator j k:ℕ):ℝ)/p)
  have ident : (rational p J K:ℝ)-(fixed p J K:ℝ)/p=∑ j∈range J,∑ k∈range K,error j k := by
    unfold rational fixed
    simp only [Rat.cast_sum,Int.cast_sum]
    simp_rw [sum_div]
    rw [←sum_sub_distrib]
    apply sum_congr rfl;intro j _
    rw [←sum_sub_distrib]
    apply sum_congr rfl;intro k _
    dsimp only [error,g]
    generalize p/denominator j k=n
    unfold denominator
    push_cast
    ring
  have hterm (j k : ℕ) : |error j k|≤1/(p:ℝ) := by
    let d := denominator j k
    have hd : 0<d := by dsimp [d,denominator];positivity
    have hd' : 0<(d:ℝ) := by exact_mod_cast hd
    have h1 : ((p/d:ℕ):ℝ)*d≤p := by exact_mod_cast Nat.div_mul_le_self p d
    have h2 : (p:ℝ)<d*(((p/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ p hd
    have hq : 0≤1/(d:ℝ)-((p/d:ℕ):ℝ)/p := by
      rw [sub_nonneg,div_le_div_iff₀ hp' hd'];linarith
    have hs : |g j k|≤1 := by
      unfold g nondivSign ThetaCotangentTriangle.reciprocalSign
      split_ifs <;> norm_num
    change |_* (1/(d:ℝ)-((p/d:ℕ):ℝ)/p)|≤_
    rw [abs_mul,abs_of_nonneg hq]
    apply (mul_le_mul_of_nonneg_right hs hq).trans
    rw [one_mul,sub_le_iff_le_add,←add_div,div_le_div_iff₀ hd' hp']
    nlinarith only [h2]
  have hrow (j : ℕ) : |∑ k∈range K,error j k|≤K*(1/(p:ℝ)) := by
    simpa using (abs_sum_le_sum_abs _ (range K)).trans (sum_le_sum (fun k _ => hterm j k))
  rw [ident]
  have T : |∑ j∈range J,∑ k∈range K,error j k|≤(J:ℝ)*(K*(1/p)) := by
    simpa using (abs_sum_le_sum_abs _ (range J)).trans (sum_le_sum (fun j _ => hrow j))
  exact T.trans_eq (by ring)

theorem size (p J K : ℕ) : |fixed p J K|≤(J:ℤ)*K*p := by
  let g := fun j k => nondivSign p (2*j+1) (2*k+1)*(p/denominator j k:ℕ)
  have cell (j k : ℕ) : |g j k|≤p := by
    have hh : |nondivSign p (2*j+1) (2*k+1)|≤1 := by
      unfold nondivSign ThetaCotangentTriangle.reciprocalSign;split_ifs <;> norm_num
    dsimp only [g]
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg (p/denominator j k))]
    exact (mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg _)).trans (by simpa using (Nat.cast_le.mpr (Nat.div_le_self p (denominator j k)) : ((p/denominator j k:ℕ):ℤ)≤p))
  have row (j : ℕ) : |∑ k∈range K,g j k|≤(K:ℤ)*p := by
    simpa using (abs_sum_le_sum_abs _ (range K)).trans (sum_le_sum (fun k _ => cell j k))
  have H : |∑ j∈range J,∑ k∈range K,g j k|≤(J:ℤ)*(K*p) := by
    simpa using (abs_sum_le_sum_abs _ (range J)).trans (sum_le_sum (fun j _ => row j))
  exact H.trans_eq (by ring)

#print axioms rounding
#print axioms size
end
end Arxiv.«2501.03234».ThetaIntegerRectangle
