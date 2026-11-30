import Green51PhysicalPlaneWindow
import Green51BinomialPlaneCountTails
import Green51PolynomialVacancyBudgets

/-! # Uniform finite error bounds near the dimension threshold -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green53BasisHoles Filter
open scoped Classical Topology

noncomputable def budget_ceiling (n : ℕ) : ℝ := (2*((n:ℝ)+2))^4*((n:ℝ)+2)^3/(2:ℝ)^n
noncomputable def chance (n : ℕ) (p : ℝ) := prob p (univ : Finset (Cube (n+2))) contains_plane

theorem window_budget {n : ℕ} {p : ℝ} (low : 1≤hole_mean n p) (high : hole_mean n p≤2*((n:ℝ)+2)) :
    budget n p≤budget_ceiling n := by
  dsimp [budget,budget_ceiling]
  gcongr

theorem window_budget_decay : Tendsto budget_ceiling atTop (𝓝 0) := by
  apply polynomial_decay 1 (C:=2) (by norm_num) (fun n : ℕ => 2*((n:ℝ)+2))
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · simp

theorem reference_lower {n : ℕ} {p g : ℝ} (lo : 0≤p) (hi : p≤1) (pos : 0<g)
    (live : 1≤hole_mean n p) (cap : hole_mean n p≤2*((n:ℝ)+2))
    (small : budget_ceiling n≤1/1024) (gap : hole_mean n p+g≤(n:ℝ)+2) :
    1-2*((n:ℝ)+2)/g^2-32*Real.sqrt (budget_ceiling n)≤chance n p := by
  have b := window_budget live cap
  have h := (physical_window lo hi live (b.trans small) 0).1
  obtain ⟨l,u⟩ := single_cell_unit lo hi
  have cast : (sites n).card*vacancy n p+g≤((n+2:ℕ):ℝ) := by push_cast; exact gap
  have lower := binomial_lower (q:=vacancy n p) (pow_nonneg l _) (pow_le_one₀ l u) pos n (n+2) cast
  change 1-hole_mean n p/g^2≤_ at lower
  change _≤chance n p at h
  linarith [div_le_div_of_nonneg_right cap (sq_nonneg g),Real.sqrt_le_sqrt b]

theorem reference_upper {n : ℕ} {p g : ℝ} (lo : 0≤p) (hi : p≤1) (pos : 0<g)
    (live : 1≤hole_mean n p) (cap : hole_mean n p≤2*((n:ℝ)+2))
    (small : budget_ceiling n≤1/1024) (gap : (n:ℝ)+2+2*g≤hole_mean n p) :
    chance n p≤2*((n:ℝ)+2)/g^2+4/(2:ℝ)^⌊g⌋₊+32*Real.sqrt (budget_ceiling n) := by
  have b := window_budget live cap
  have h := (physical_window lo hi live (b.trans small) ⌊g⌋₊).2
  obtain ⟨l,u⟩ := single_cell_unit lo hi
  have cast : ((n+2+⌊g⌋₊:ℕ):ℝ)+g≤(sites n).card*vacancy n p := by
    push_cast
    change _≤hole_mean n p
    linarith [Nat.floor_le pos.le]
  have upper := binomial_upper (q:=vacancy n p) (pow_nonneg l _) (pow_le_one₀ l u) pos n (n+2+⌊g⌋₊) cast
  change _≤hole_mean n p/g^2 at upper
  change chance n p≤_ at h
  linarith [div_le_div_of_nonneg_right cap (sq_nonneg g),Real.sqrt_le_sqrt b]

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.window_budget
#print axioms Green51OmissionHyperplaneWindow.window_budget_decay
#print axioms Green51OmissionHyperplaneWindow.reference_lower
#print axioms Green51OmissionHyperplaneWindow.reference_upper
