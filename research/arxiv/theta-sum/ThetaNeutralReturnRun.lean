import ThetaInducedPrefixDensity

/-! Exact neutral runs, their Jacobians and the telescoping induced entrance mass. -/
noncomputable section
open Set Finset
namespace Arxiv.«2501.03234».ThetaNeutralReturnRun
open ThetaPrefixCellIntegral ThetaPrefixInterlacing ThetaUnsignedPrefixCutoff ThetaInducedPrefixDensity

def den (s : ℕ) (x : ℝ) := 1+(s : ℝ)*(1-x)
def point (s : ℕ) (x : ℝ) := 1-(1-x)/den s x
def jac (s : ℕ) (x : ℝ) := (den s x)⁻¹^2

lemma den_ge {s : ℕ} {x : ℝ} (hx : x ≤ 1) : 1 ≤ den s x :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx))

lemma den_le {s : ℕ} {x : ℝ} (hx : 0 ≤ x) : den s x ≤ (s : ℝ)+1 := by
  unfold den
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hx]

theorem point_mem (s : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : point s x ∈ Icc (0 : ℝ) 1 := by
  have hp := zero_lt_one.trans_le (den_ge (s := s) hx.2)
  have hh := div_le_self (sub_nonneg.mpr hx.2) (den_ge (s := s) hx.2)
  exact ⟨by unfold point; linarith [hx.1], sub_le_self _ (div_nonneg (sub_nonneg.mpr hx.2) hp.le)⟩

lemma point_lt (s : ℕ) {x : ℝ} (hx : x < 1) : point s x < 1 :=
  sub_lt_self _ (div_pos (sub_pos.mpr hx) (zero_lt_one.trans_le (den_ge hx.le)))

lemma den_next (s : ℕ) (x : ℝ) : den (s+1) x = den s x + (1-x) := by
  unfold den
  push_cast
  ring

lemma link (s : ℕ) {x : ℝ} (hx : x ≤ 1) :
    inc 0 (point s x) = den s x / den (s+1) x := by
  have hd := zero_lt_one.trans_le (den_ge (s := s) hx)
  have hn := zero_lt_one.trans_le (den_ge (s := s+1) hx)
  simp only [inc,Nat.cast_zero,zero_add,mul_one,point]
  rw [show 2-(1-(1-x)/den s x) = den (s+1) x/den s x by rw [den_next]; field_simp; ring,inv_div]

theorem next (s : ℕ) {x : ℝ} (hx : x ≤ 1) : point (s+1) x = inc 0 (point s x) := by
  rw [link s hx]
  unfold point
  have hn := zero_lt_one.trans_le (den_ge (s := s+1) hx)
  field_simp
  linarith only [den_next s x]

lemma jac_next (s : ℕ) {x : ℝ} (hx : x ≤ 1) :
    jac (s+1) x = jac s x*(inc 0 (point s x))^2 := by
  rw [link s hx]
  have hd := zero_lt_one.trans_le (den_ge (s := s) hx)
  have hn := zero_lt_one.trans_le (den_ge (s := s+1) hx)
  unfold jac
  field_simp

theorem entrance (L : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (∑ s ∈ range L, jac s x*rho (point s x)) ≤ invariant x := by
  have hpos (s : ℕ) : 0 ≤ invariant (point s x) := by
    have hb := point_mem s (Ico_subset_Icc_self hx)
    have hl := point_lt s hx.2
    unfold invariant
    apply inv_nonneg.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (show 0 ≤ 1+point s x by linarith [hb.1])]
  have hs (k : ℕ) : (∑ s ∈ range k, jac s x*rho (point s x)) =
      invariant x - jac k x*invariant (point k x) := by
    induction k with
    | zero => simp [jac,point,den]
    | succ k ih =>
      rw [sum_range_succ,ih,neutral (x := point k x) ⟨(point_mem _ (Ico_subset_Icc_self hx)).1,point_lt _ hx.2⟩,
        next k hx.2.le,jac_next k hx.2.le]
      simp only [left,weight,inc,Nat.cast_zero,zero_add,mul_one]
      ring
  rw [hs]
  exact sub_le_self _ (mul_nonneg (sq_nonneg _) (hpos _))

#print axioms next
#print axioms entrance
end Arxiv.«2501.03234».ThetaNeutralReturnRun
