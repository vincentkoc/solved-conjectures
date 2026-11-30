import Green51MissingPlaneRecognition
import Green51MarkEventArithmetic
import Green51VacancyCalibration

/-! # Monotonicity of binary sumset planes in the sampling probability -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green39WeightedSubsetAverage Green53BasisHoles
open scoped Classical Pointwise
variable {X : Type*} [DecidableEq X]

theorem sampling_mono {p r : ℝ} (lo : 0≤p) (ord : p≤r) (hi : r≤1) (T : Finset X)
    (f : Finset X → ℝ) (hf : Monotone f) : expect p T f≤expect r T f := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [Green51GrowingOmissionLaw.expect]
  | @insert x T out ih =>
    let g (D : Finset X) := f (insert x D)
    have i := ih f hf
    have j := ih g (fun _ _ sub => hf (insert_subset_insert _ sub))
    have rising : expect r T f≤expect r T g :=
      avg_mono (lo.trans ord) (sub_nonneg.mpr hi) T (fun D _ => hf (subset_insert _ D))
    rw [expect_insert p out,expect_insert r out]
    change (1-p)*expect p T f+p*expect p T g≤(1-r)*expect r T f+r*expect r T g
    nlinarith only [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr (ord.trans hi)),
      mul_le_mul_of_nonneg_left j lo,mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr rising)]

theorem plane_mono (n : ℕ) {p r : ℝ} (lo : 0≤p) (ord : p≤r) (hi : r≤1) :
    prob p (univ : Finset (Cube (n+2))) contains_plane≤prob r (univ : Finset (Cube (n+2))) contains_plane := by
  apply sampling_mono lo ord hi
  intro A B sub
  by_cases h : contains_plane A
  · obtain ⟨f,c,hn,all⟩ := h
    have hb : contains_plane B := ⟨f,c,hn,fun x hx => add_subset_add sub sub (all x hx)⟩
    simp [show contains_plane A from ⟨f,c,hn,all⟩,hb]
  · simp [h]; split <;> norm_num

theorem mean_strict (n : ℕ) : StrictAntiOn (hole_mean n) (Set.Icc 0 1) := by
  intro p hp r hr h
  have s : p^2<r^2 := pow_lt_pow_left₀ h hp.1 (by decide : 2≠0)
  have non : 0≤1-r^2 := by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  have sc : single_cell r< single_cell p :=
    pow_lt_pow_left₀ (sub_lt_sub_left s 1) non (by decide : 2≠0)
  have size : 0<(sites n).card := by rw [sites_card]; have := Nat.two_pow_pos n; omega
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast size)
  exact pow_lt_pow_left₀ sc (sq_nonneg _) (pow_ne_zero _ (by decide))

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.sampling_mono
#print axioms Green51OmissionHyperplaneWindow.plane_mono
#print axioms Green51OmissionHyperplaneWindow.mean_strict
