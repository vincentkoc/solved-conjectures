import FeitThompsonHarmonicDerivative

/-! # A sharp lower Mertens bound in a fixed reduced residue class -/

open Finset Real
namespace FeitThompsonPrimeConjecture.PrimeRows

theorem discounted_nonneg (A : Set ℕ) (z : ℕ) (t : ℝ) : 0≤discounted A z t := by
  classical
  apply sum_nonneg
  intro n hn
  split <;> positivity

theorem discounted_le_zero_exponent (A : Set ℕ) (z : ℕ) {t : ℝ} (ht : 0≤t) :
    discounted A z t ≤ discounted A z 0 := by
  apply sum_le_sum
  intro n hn
  by_cases h : n.Prime ∧ n∈A
  · simp only [h.1,h.2,and_self,if_true,add_zero]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast h.1.one_le) (by linarith)
  · simp [h]

theorem progression_mertens_lower {m : ℕ} [NeZero m] (a : ZMod m) (ha : IsUnit a) :
    ∃ D : ℝ, 0≤D ∧ ∀ z : ℕ, 1≤log (z:ℝ) →
      (m.totient:ℝ)⁻¹*log (log z)-D ≤ discounted {n | (n:ZMod m)=a} z 0 := by
  obtain ⟨C,B,cn,bn,bound⟩ := partial_pole_lower a ha
  refine ⟨C+B,add_nonneg cn bn,?_⟩
  intro z hz
  let A := {n : ℕ | (n:ZMod m)=a}
  let c := (m.totient:ℝ)⁻¹
  let L := log (z:ℝ)
  let u := L⁻¹
  have Lpos : 0<L := lt_of_lt_of_le zero_lt_one hz
  have up : 0<u := inv_pos.mpr Lpos
  have u1 : u≤1 := inv_le_one_of_one_le₀ hz
  have zbig : 1<z := by
    by_contra! h
    interval_cases z <;> norm_num at hz
  let F (t : ℝ) := discounted A z t+c*log t-C*t+(B/L)*t⁻¹
  let slope (t : ℝ) := -partialLog A z t+c/t-C-B/(t^2*L)
  have derivF (t : ℝ) (ht : 0<t) : HasDerivAt F (slope t) t := by
    have h := (((discounted_deriv A z t).add ((hasDerivAt_log ht.ne').const_mul c)).sub
      ((hasDerivAt_id t).const_mul C)).add
      (((hasDerivAt_id t).inv ht.ne').const_mul (B/L))
    convert h using 1 <;> first | rfl | (dsimp [slope]; ring)
  have ant : AntitoneOn F (Set.Icc u 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun t ht => (derivF t (up.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (derivF t (up.trans_le (interior_subset ht).1)).hasDerivWithinAt)
    intro t ht
    obtain ⟨lo,hi⟩ := interior_subset ht
    have hh := bound z zbig t (up.trans_le lo) hi
    change c/t-C-B/(t^2*L) ≤ partialLog A z t at hh
    dsimp [slope]
    linarith
  have ends := ant (Set.left_mem_Icc.mpr u1) (Set.right_mem_Icc.mpr u1) u1
  have lu : log u = -log L := log_inv _
  have e : (B/L)*u⁻¹=B := by dsimp [u]; rw [inv_inv]; field_simp
  dsimp only [F] at ends
  rw [lu,e,log_one,inv_one] at ends
  have g0 := discounted_nonneg A z 1
  have g1 := discounted_le_zero_exponent A z up.le
  have d0 : 0≤B/L := div_nonneg bn Lpos.le
  change c*log L-(C+B) ≤ discounted A z 0
  linarith only [ends,g0,g1,d0,mul_nonneg cn up.le]

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.discounted_nonneg
#print axioms FeitThompsonPrimeConjecture.PrimeRows.discounted_le_zero_exponent
#print axioms FeitThompsonPrimeConjecture.PrimeRows.progression_mertens_lower
