import CunninghamJonesDyadicLinearForm
import CunninghamJonesDyadicParameterRange
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Specializing the three-logarithm inequality suffices for the unrestricted parameter range. -/
namespace CunninghamChain.JonesPellGap

/-- The real three-factor lower bound needed from Matveev for two fixed triples. -/
def ThreeLogBound : Prop :=
  ∀ (s : ℤ) (i l : ℕ), (s=64 ∨ s= -64) → 0 < i → i < l+6 →
    let error := coefficient s*alpha^i/2^(l+1)-1
    0 < error → -(10:ℝ)^15*(1+Real.log (l+6)) < Real.log error

private theorem bound_from_logs {l : ℕ} {e : ℝ}
    (pos : 0 < e) (upper : e<11/(2^(l+1):ℝ)^2)
    (lower : -(10:ℝ)^15*(1+Real.log (l+6)) < Real.log e) : l+6<10^40 := by
  have est := Real.log_lt_log pos upper
  rw [Real.log_div (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at est
  push_cast at est
  let x : ℝ := l+6
  have xp : 0<x := by dsimp [x];positivity
  have sq := Real.sq_sqrt xp.le
  have root := Real.sqrt_pos.mpr xp
  have logarithm : Real.log x ≤ 2*(Real.sqrt x-1) := by
    have h := Real.log_le_sub_one_of_pos root
    rw [Real.log_sqrt xp.le] at h
    linarith
  have eleven := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<11)
  have two := Real.log_two_gt_d9
  have simple : (l:ℝ)+1 ≤ ((l:ℝ)+1)*2*Real.log 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (l:ℝ)+1 by positivity) (show 0 ≤ 2*Real.log 2-1 by linarith)]
  change -(10:ℝ)^15*(1+Real.log x)<Real.log e at lower
  have linear : x < 2*(10:ℝ)^15*Real.sqrt x+15 := by
    dsimp [x] at *
    linarith only [est,lower,eleven,logarithm,simple]
  have small : Real.sqrt x < 10^20 := by
    by_contra! far
    have prod := mul_nonneg (show 0 ≤ Real.sqrt x-10^20 by linarith)
      (show 0 ≤ Real.sqrt x+10^20-2*(10:ℝ)^15 by linarith)
    nlinarith only [linear,prod,sq]
  have final : x < 10^40 := by nlinarith only [sq,root,small,mul_pos (sub_pos.mpr small) (show 0<Real.sqrt x+10^20 by positivity)]
  change (l:ℝ)+6 < 10^40 at final
  exact_mod_cast final

theorem norm_classification_of_three_log_bound (lower : ThreeLogBound) {l v : ℕ} (lo : 2 ≤ l)
    (eq : 3*v^2=(2^l)^2+11) : l=2 ∨ l=3 ∨ l=6 := by
  rcases dyadic_norm_classification lo eq with a|b|c|far
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr c)
  have big : 10^40 ≤ plusIndex := by decide +kernel
  obtain ⟨s,i,sg,pos,lt,ep,eu⟩ := small_form_of_norm (by omega) eq
  have lim := bound_from_logs ep eu (lower s i l sg pos lt ep)
  omega

theorem exceptional_location_of_three_log_bound (lower : ThreeLogBound) {t : ℕ}
    (ht : JonesParameterGap.exceptional t) : t=3 ∨ t=9 := by
  obtain ⟨lo,odd,j,hj,cp,red⟩ := ht
  obtain ⟨u,_,eq⟩ := JonesParameterGap.norm_of_reducible lo odd hj cp red
  obtain ⟨k,rfl⟩ := odd
  have form : 3*(2*u+1)^2=(2^(k+2))^2+11 := by
    simpa only [←pow_mul,show (k+2)*2=2*k+1+3 by omega] using eq
  have := norm_classification_of_three_log_bound lower (by omega : 2 ≤ k+2) form
  omega

/-- All nonnegative solutions, including the exponent zero omitted by the Jones application. -/
theorem norm_solutions_of_three_log_bound (lower : ThreeLogBound) (l v : ℕ) :
    3*v^2=(2^l)^2+11 ↔ (l,v) ∈ ({(0,2),(2,3),(3,5),(6,37)} : Finset (ℕ × ℕ)) := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · intro eq
    by_cases lo : 2 ≤ l
    · rcases norm_classification_of_three_log_bound lower lo eq with rfl|rfl|rfl <;>
        norm_num at eq ⊢ <;> nlinarith
    · have hp : v ≤ 2 := by
        by_contra! high
        have g := Nat.pow_le_pow_left (by omega : 3 ≤ v) 2
        interval_cases l <;> norm_num at eq g <;> omega
      interval_cases l <;> interval_cases v <;> first | decide | norm_num at eq
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

#print axioms norm_solutions_of_three_log_bound
#print axioms norm_classification_of_three_log_bound
#print axioms exceptional_location_of_three_log_bound
end CunninghamChain.JonesPellGap
