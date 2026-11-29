import ThetaPrefixWordMass

/-! The total length kept after reserving a left margin for downward grid rounding. -/
noncomputable section
open Set Finset MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrefixGridMargins
open ThetaPrefixDigitCells ThetaPrefixWordMass ThetaPrefixAlphabetLoss

def edge (I : Cell) (h : ℝ) : ℝ := min (I.lo+h) I.hi
def safe (I : Cell) (h : ℝ) : Set ℝ := Ioo (edge I h) I.hi
def mark (I : Cell) (h x : ℝ) : ℝ := (safe I h).indicator (fun _ => 1) x

lemma edge_ge (I : Cell) {h : ℝ} (hh : 0 ≤ h) : I.lo ≤ edge I h :=
  le_min (by linarith) I.ordered.le

lemma inside_of_safe {I : Cell} {h x : ℝ} (hh : 0 ≤ h) (hx : x ∈ safe I h) : x ∈ I.inside :=
  ⟨(edge_ge I hh).trans_lt hx.1,hx.2⟩

theorem rounded {I : Cell} {h x y : ℝ} (hx : x ∈ safe I h) (hl : x-h ≤ y) (hr : y ≤ x) :
    y ∈ I.inside := by
  obtain h | h := min_lt_iff.mp hx.1
  · exact ⟨by linarith, hr.trans_lt hx.2⟩
  · exact False.elim (lt_asymm h hx.2)

lemma mark_integrable (I : Cell) (h : ℝ) : IntervalIntegrable (mark I h) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) := integrableOn_const (by simp [Real.volume_Ioc])
  exact hc.indicator measurableSet_Ioo

lemma mark_integral (I : Cell) {h : ℝ} (hh : 0 ≤ h) :
    (∫ x in (0 : ℝ)..1, mark I h x) = I.hi-edge I h := by
  have sub : safe I h ⊆ Ioc 0 1 := by
    intro x hx
    exact ⟨(I.bottom.trans (edge_ge I hh)).trans_lt hx.1,hx.2.le.trans I.top⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold mark
  rw [setIntegral_indicator (show MeasurableSet (safe I h) from measurableSet_Ioo),inter_eq_right.mpr sub,setIntegral_const]
  simp only [safe, smul_eq_mul,mul_one]
  exact Real.volume_real_Ioo_of_le (min_le_right _ _)

def coverage (K t : ℕ) (h x : ℝ) : ℝ := ∑ w : Word K t, mark (cell w) h x

lemma coverage_integrable (K t : ℕ) (h : ℝ) : IntervalIntegrable (coverage K t h) volume 0 1 := by
  have he : coverage K t h = ∑ w : Word K t, mark (cell w) h := by
    funext x
    simp [coverage,Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum univ (fun (w : Word K t) _ => mark_integrable (cell w) h)

theorem uncovered (K t : ℕ) (hK : 0 < K) {h : ℝ} (hh : 0 ≤ h) :
    1 - (∫ x in (0 : ℝ)..1, coverage K t h x) ≤
      (t : ℝ)*(4/3)*cutoff K + ((2*K)^t : ℕ)*h := by
  have each (w : Word K t) : (cell w).hi-(cell w).lo ≤
      (∫ x in (0 : ℝ)..1, mark (cell w) h x) + h := by
    rw [mark_integral _ hh]
    unfold edge
    linarith [min_le_left ((cell w).lo+h) (cell w).hi]
  have all := sum_le_sum (s := univ) (fun w _ => each w)
  rw [total_length,sum_add_distrib] at all
  simp only [sum_const,card_univ,nsmul_eq_mul,count] at all
  unfold coverage
  rw [intervalIntegral.integral_finsetSum (fun w _ => mark_integrable (cell w) h)]
  linarith [loss K t hK]

theorem coverage_one {K t : ℕ} {h x : ℝ} (hh : 0 ≤ h)
    {w : Word K t} (hw : x ∈ safe (cell w) h) : coverage K t h x = 1 := by
  classical
  unfold coverage
  rw [sum_eq_single w]
  · exact indicator_of_mem hw _
  · intro v _ hne
    apply indicator_of_notMem
    intro hv
    exact hne (unique_word (inside_of_safe hh hv) (inside_of_safe hh hw))
  · simp

theorem coverage_zero {K t : ℕ} {h x : ℝ} (hn : ∀ w : Word K t, x ∉ safe (cell w) h) :
    coverage K t h x = 0 := sum_eq_zero fun w _ => indicator_of_notMem (hn w) _

#print axioms uncovered
#print axioms rounded

end Arxiv.«2501.03234».ThetaPrefixGridMargins
