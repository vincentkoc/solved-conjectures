import ThetaAspectRationalRectangle
import ThetaIntegerRectangle

/-! One modular inverse per row and a freely chosen integer denominator for the output. -/
namespace Arxiv.«2501.03234».ThetaAspectIntegerRectangle
open Finset ThetaAspectRationalRectangle ThetaContractedThetaRows ThetaCotangentTriangle
open ThetaIntegerRectangle (denominator)

def evaluate (p Y J K Q : ℕ) : ℤ := ∑ j∈range J,
  let u := 2*j+1
  let a := (p:ZMod u)⁻¹
  ∑ k∈range (min K (start j Y)),
    let v := 2*k+1
    let bit : ℤ := if ((v:ZMod u)*a).val%2=1 then 1 else -1
    bit*(Q/(u*v):ℕ)

theorem rounding (p Y J K : ℕ) {Q : ℕ} (hQ : 0<Q) :
    |(rational p Y J K:ℝ)-(evaluate p Y J K Q:ℝ)/Q|≤(J:ℝ)*K/Q := by
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  let g := fun j k => (reciprocalSign p (2*j+1) (2*k+1):ℝ)
  let error := fun j k => g j k*(1/(denominator j k:ℝ)-((Q/denominator j k:ℕ):ℝ)/Q)
  have ident : (rational p Y J K:ℝ)-(evaluate p Y J K Q:ℝ)/Q=∑ j∈range J,∑ k∈range (min K (start j Y)),error j k := by
    change (rational p Y J K:ℝ)-((∑ j∈range J,∑ k∈range (min K (start j Y)),reciprocalSign p (2*j+1) (2*k+1)*(Q/denominator j k:ℕ):ℤ):ℝ)/Q=_
    unfold rational
    simp only [Rat.cast_sum,Int.cast_sum]
    simp_rw [sum_div]
    rw [←sum_sub_distrib]
    apply sum_congr rfl;intro j _
    rw [←sum_sub_distrib]
    apply sum_congr rfl;intro k _
    dsimp only [error,g]
    generalize Q/denominator j k=n
    unfold denominator
    push_cast
    ring
  have hterm (j k : ℕ) : |error j k|≤1/(Q:ℝ) := by
    let d := denominator j k
    have hd : 0<d := by dsimp [d,denominator];positivity
    have hd' : 0<(d:ℝ) := by exact_mod_cast hd
    have h1 : ((Q/d:ℕ):ℝ)*d≤Q := by exact_mod_cast Nat.div_mul_le_self Q d
    have h2 : (Q:ℝ)<d*(((Q/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ Q hd
    have hq : 0≤1/(d:ℝ)-((Q/d:ℕ):ℝ)/Q := by
      rw [sub_nonneg,div_le_div_iff₀ hQ' hd'];linarith
    have hs : |g j k|≤1 := by
      unfold g reciprocalSign
      split_ifs <;> norm_num
    change |_* (1/(d:ℝ)-((Q/d:ℕ):ℝ)/Q)|≤_
    rw [abs_mul,abs_of_nonneg hq]
    apply (mul_le_mul_of_nonneg_right hs hq).trans
    rw [one_mul,sub_le_iff_le_add,←add_div,div_le_div_iff₀ hd' hQ']
    nlinarith only [h2]
  have hrow (j : ℕ) : |∑ k∈range (min K (start j Y)),error j k|≤K*(1/(Q:ℝ)) := by
    apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=range (min K (start j Y))) (fun k _ => hterm j k))).trans
    simp only [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) (by positivity)
  rw [ident]
  have T : |∑ j∈range J,∑ k∈range (min K (start j Y)),error j k|≤(J:ℝ)*(K*(1/Q)) := by
    simpa using (abs_sum_le_sum_abs _ (range J)).trans (sum_le_sum (fun j _ => hrow j))
  exact T.trans_eq (by ring)

#print axioms rounding
end Arxiv.«2501.03234».ThetaAspectIntegerRectangle
