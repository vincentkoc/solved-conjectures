import Green51CayleyEventCounts
import Green51SpatialMenuLimit

/-! # Uniform control for every vertex rectangle and every finite event of pair counts -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51SlicePoissonHistogram
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def cut_failures (n s : ℕ) (lam ε : ℝ) : Finset (Finset (Cube n)) :=
  (Ω n s).filter fun A => ∃ U V : Finset (Cube n), ∃ J : Finset ℕ,
    ε≤|rect_event A U V J-area U V*(∑ j∈J,poisson_mass lam j)|

theorem control_atom {n s m : ℕ} (large : 3≤Fintype.card (Cube n)) (a : Cube n) (nz : a≠0)
    (A U V : Finset (Cube n)) (mem : A∈Ω n s) {δ lam : ℝ} (dp : 0≤δ) (floor : 1≤δ*(2:ℝ)^n)
    (out : A∉menu_failures n s m (δ*(2:ℝ)^n)) {j : ℕ} (hj : j∈range m)
    (near : |point_probability n s a j-poisson_mass lam j|≤δ) :
    |rect_atom A U V j-area U V*poisson_mass lam j|≤3*δ := by
  apply atom_cut A U V j (by positivity)
  intro r
  have test : ∀ l,0≤atom_test j l ∧ atom_test j l≤1 := by
    intro l;unfold atom_test;split_ifs <;> norm_num
  have good : |score (phase r) (atom_test j) A-score_mean s (phase r) (atom_test j)|≤δ*(2:ℝ)^n :=
    (lt_of_not_ge (fun bad => out (mem_filter.mpr ⟨mem,r,j,hj,bad⟩))).le
  have b := fourier_comparison s large _ test A r a nz (poisson_mass lam j) good
  rw [average_atom] at b
  linarith only [b,floor,mul_le_mul_of_nonneg_left near (show 0≤(2:ℝ)^n by positivity)]

theorem cut_transfer {n s m : ℕ} (large : 3≤Fintype.card (Cube n)) (a : Cube n) (nz : a≠0)
    {lam ε δ : ℝ} (hl : 0≤lam) (ep : 0<ε) (dp : 0≤δ) (floor : 1≤δ*(2:ℝ)^n)
    (tail : 1-ε/4≤∑ j∈range m,poisson_mass lam j) (budget : ε/4+2*(m:ℝ)*(3*δ)<ε)
    (near : ∀ j∈range m,|point_probability n s a j-poisson_mass lam j|≤δ) :
    cut_failures n s lam ε⊆menu_failures n s m (δ*(2:ℝ)^n) := by
  intro A hA
  obtain ⟨mem,U,V,J,bad⟩ := mem_filter.mp hA
  by_contra out
  have all := scaled_events (rect_atom A U V) (poisson_mass lam)
    (fun j => by unfold rect_atom atom_test;positivity) (fun j => by unfold poisson_mass;positivity)
    (area_bounds U V).1 (area_bounds U V).2 (rect_capacity A U V) (poisson_cap hl)
    (range m) (by positivity : 0≤3*δ) (by positivity : 0≤ε/4)
    (fun j hj => control_atom large a nz A U V mem dp floor out hj (near j hj)) tail J
  rw [event_sum,card_range] at all
  linarith

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.cut_failures
#print axioms Green51PoissonCayleyMixing.control_atom
#print axioms Green51PoissonCayleyMixing.cut_transfer
