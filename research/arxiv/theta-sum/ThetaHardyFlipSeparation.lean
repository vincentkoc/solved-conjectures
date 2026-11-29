import ThetaHardyFlipMass

/-! A prime-coordinate flip changes every Hardy mark of degree at least one by a
quantity uniformly comparable to the inverse prime power. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyFlipSeparation
open ThetaHardyFlipTerms ThetaHardyFlipMass ThetaHardyPowerFunction ThetaProfiniteUnits
open ThetaPrimeCoordinateFlip ThetaHardyPowerReflection

lemma inject {p : ℕ} (hp : p.Prime) : Function.Injective (stretch p) := by
  rintro ⟨u,b⟩ ⟨v,c⟩ h
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  exact Prod.ext ha (Nat.mul_left_cancel hp.pos hb)

lemma all {p : ℕ} (hp : p.Prime) {d : ℝ} (hd : 0<d) (x : G) :
    mark d (flip hp*x)-mark d x=∑' z,changeAt hp d x (stretch p z) := by
  unfold mark
  rw [← (summable_term hd _).tsum_sub (summable_term hd _)]
  apply ((inject hp).tsum_eq _).symm
  rintro ⟨u,b⟩ hs
  change changeAt hp d x (u,b)≠0 at hs
  by_cases h : p∣b
  · obtain ⟨c,rfl⟩ := h
    exact ⟨(u,c),rfl⟩
  · exact (hs (unchanged hp h d x)).elim

theorem displacement {p : ℕ} (hp : p.Prime) (ho : p%2=1) {d : ℝ} (hd : 1≤d) (x : G) :
    (7/8)*scale p d ≤ |mark d (flip hp*x)-mark d x| ∧
    |mark d (flip hp*x)-mark d x| ≤ (25/8)*scale p d := by
  let f (z : ℕ×ℕ) := changeAt hp d x (stretch p z)
  have pos := scale_pos hp d
  have dp : 0<d := by linarith
  have hf : Summable f := ((summable_term dp (flip hp*x)).sub (summable_term dp x)).comp_injective (inject hp)
  have hf' := summable_rest hf
  have hb := (summable_rest (summable dp)).mul_left (2*scale p d)
  have bounded (z : ℕ×ℕ) : ‖rest f z‖≤2*scale p d*rest (massTerm d) z := by
    rw [Real.norm_eq_abs]
    by_cases h : z=anchor
    · simp [rest,h]
    · simp only [rest,if_neg h]
      exact major p hp d x z
  have H := (norm_tsum_le_tsum_norm hf'.norm).trans (hf'.norm.tsum_le_tsum bounded hb)
  rw [Real.norm_eq_abs,tsum_mul_left] at H
  have H' := H.trans (mul_le_mul_of_nonneg_left (tail_bound hd) (by linarith only [pos]))
  have re := hf.tsum_eq_add_tsum_ite anchor
  change (∑' z, f z)=f anchor+∑' z,rest f z at re
  rw [all hp dp x]
  change (7/8)*scale p d≤|∑' z,f z| ∧ |∑' z,f z|≤_
  rw [re]
  have lead : |f anchor|=2*scale p d := first hp ho d x
  have left := abs_sub_abs_le_abs_sub (f anchor) (f anchor+(∑' z,rest f z))
  have subeq : f anchor-(f anchor+(∑' z,rest f z))= -(∑' z,rest f z) := by ring
  rw [subeq,abs_neg,lead] at left
  have right := abs_add_le (f anchor) (∑' z,rest f z)
  rw [lead] at right
  constructor <;> linarith only [left,right,H']

#print axioms displacement
end Arxiv.«2501.03234».ThetaHardyFlipSeparation
