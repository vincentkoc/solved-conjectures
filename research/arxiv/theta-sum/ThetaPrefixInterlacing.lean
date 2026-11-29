import Mathlib

/-! Interlacing for the signed full-branch transfer of the even continued fraction. -/
noncomputable section
open Set Filter Topology

namespace Arxiv.«2501.03234».ThetaPrefixInterlacing

abbrev unitInterval := Icc (0 : ℝ) 1

def weight (w : ℝ → ℝ) (a : ℝ) : ℝ := w a⁻¹ * (a⁻¹)^2

def left (w : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := weight w (2*((n : ℝ)+1)-x)
def right (w : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := weight w (2*((n : ℝ)+1)+x)

def full (w : ℝ → ℝ) (x : ℝ) : ℝ := ∑' n, (left w n x - right w n x)

def Cone (w : ℝ → ℝ) := (∀ x ∈ unitInterval, 0 ≤ w x) ∧ MonotoneOn w unitInterval

private lemma inv_mem {a : ℝ} (ha : 1 ≤ a) : a⁻¹ ∈ unitInterval := by
  exact ⟨inv_nonneg.mpr (by linarith), (inv_le_one₀ (by linarith : 0 < a)).mpr ha⟩

lemma weight_nonneg {w : ℝ → ℝ} (hw : Cone w) {a : ℝ} (ha : 1 ≤ a) :
    0 ≤ weight w a := mul_nonneg (hw.1 _ (inv_mem ha)) (sq_nonneg _)

lemma weight_anti {w : ℝ → ℝ} (hw : Cone w) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    weight w b ≤ weight w a := by
  have hb := ha.trans hab
  have hi : b⁻¹ ≤ a⁻¹ := (inv_le_inv₀ (by linarith) (by linarith)).mpr hab
  exact mul_le_mul (hw.2 (inv_mem hb) (inv_mem ha) hi)
    (pow_le_pow_left₀ (inv_mem hb).1 hi 2) (sq_nonneg _) (hw.1 _ (inv_mem ha))

def majorant (n : ℕ) : ℝ := (((n : ℝ)+1)⁻¹)^2

lemma summable_majorant : Summable majorant := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  unfold majorant
  simpa only [Nat.cast_add, Nat.cast_one, inv_pow] using h

lemma left_bound {w : ℝ → ℝ} (hw : Cone w) (n : ℕ) {x : ℝ} (hx : x ∈ unitInterval) :
    left w n x ≤ w 1 * majorant n := by
  have hn : 0 ≤ (n : ℝ) := n.cast_nonneg
  have ha : 1 ≤ 2*((n : ℝ)+1)-x := by linarith [hx.2]
  have hi : (2*((n : ℝ)+1)-x)⁻¹ ≤ ((n : ℝ)+1)⁻¹ :=
    (inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith [hx.2])
  exact mul_le_mul (hw.2 (inv_mem ha) (by norm_num [unitInterval]) (inv_mem ha).2)
    (pow_le_pow_left₀ (inv_mem ha).1 hi 2) (sq_nonneg _) (hw.1 1 (by norm_num [unitInterval]))

lemma between {w : ℝ → ℝ} (hw : Cone w) (n : ℕ) {x : ℝ} (hx : x ∈ unitInterval) :
    0 ≤ left w (n+1) x ∧ left w (n+1) x ≤ right w n x ∧ right w n x ≤ left w n x := by
  have hn : 0 ≤ (n : ℝ) := n.cast_nonneg
  unfold left right
  push_cast
  exact ⟨weight_nonneg hw (by linarith [hx.2]),
    weight_anti hw (by linarith [hx.1]) (by linarith [hx.2]),
    weight_anti hw (by linarith [hx.2]) (by linarith [hx.1])⟩

lemma sums {w : ℝ → ℝ} (hw : Cone w) {x : ℝ} (hx : x ∈ unitInterval) :
    Summable (fun n => left w n x) ∧ Summable (fun n => right w n x) := by
  have h := fun n => between hw n hx
  have ha := Summable.of_nonneg_of_le (fun n => (h n).1.trans ((h n).2.1.trans (h n).2.2))
    (fun n => left_bound hw n hx) (summable_majorant.mul_left (w 1))
  exact ⟨ha, Summable.of_nonneg_of_le (fun n => (h n).1.trans (h n).2.1)
    (fun n => (h n).2.2) ha⟩

theorem defect_bounds {w : ℝ → ℝ} (hw : Cone w) {x : ℝ} (hx : x ∈ unitInterval) :
    0 ≤ left w 0 x - full w x ∧ left w 0 x - full w x ≤ right w 0 x := by
  obtain ⟨ha,hb⟩ := sums hw hx
  have hs := (summable_nat_add_iff 1).2 ha
  have ht := (summable_nat_add_iff 1).2 hb
  have hab := hs.tsum_le_tsum (fun n => (between hw n hx).2.1) hb
  have hba := ht.tsum_le_tsum (fun n => (between hw (n+1) hx).2.2) hs
  unfold full
  rw [ha.tsum_sub hb]
  constructor <;> linarith [ha.tsum_eq_zero_add, hb.tsum_eq_zero_add]

theorem endpoint {w : ℝ → ℝ} (hw : Cone w) : full w 1 = w 1 := by
  obtain ⟨ha,hb⟩ := sums hw (x := 1) (by norm_num [unitInterval])
  have he : (fun n => right w n 1) = (fun n => left w (n+1) 1) := by
    funext n
    unfold right left
    congr 1
    push_cast
    ring
  unfold full
  rw [ha.tsum_sub hb, he]
  have hz : left w 0 1 = w 1 := by norm_num [left,weight]
  linarith [ha.tsum_eq_zero_add]

theorem full_cone {w : ℝ → ℝ} (hw : Cone w) : Cone (full w) := by
  constructor
  · intro x hx
    exact tsum_nonneg fun n => sub_nonneg.mpr (between hw n hx).2.2
  · intro x hx y hy hxy
    obtain ⟨hx₁,hx₂⟩ := sums hw hx
    obtain ⟨hy₁,hy₂⟩ := sums hw hy
    apply (hx₁.sub hx₂).tsum_le_tsum _ (hy₁.sub hy₂)
    intro n
    have hn : 0 ≤ (n : ℝ) := n.cast_nonneg
    exact sub_le_sub (weight_anti hw (by linarith [hy.2]) (by linarith))
      (weight_anti hw (by linarith [hx.1]) (by linarith))

#print axioms defect_bounds
#print axioms endpoint
#print axioms full_cone

end Arxiv.«2501.03234».ThetaPrefixInterlacing
