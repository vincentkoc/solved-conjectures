import MaxwellCanonicalField

/-! # Positive collinear equilibria lie on the charge line -/

namespace Arxiv.«2607.27197».CollinearMaxwell

/-- The line is parametrized without choosing an origin or rotating coordinates. -/
def point (o u : Space) (t : ℝ) : Space := o + t • u

lemma point_sub (o u : Space) (s t : ℝ) : point o u t - point o u s = (t-s) • u := by
  simp [point, sub_smul]

/-- Positivity makes the total Coulomb weight nonzero. The vector equation then gives
the parameter of an equilibrium as a positively weighted mean of the charge parameters. -/
theorem equilibrium_on_line {n : ℕ} (hn : 0 < n) (q s : Fin n → ℝ) (hq : ∀ i, 0 < q i)
    (o u : Space) {x : Space} (hx : x ∈ equilibria q (fun i => point o u (s i))) :
    ∃ t : ℝ, x = point o u t := by
  obtain ⟨hx0,hforce⟩ := (mem_equilibria_iff q _ x).mp hx
  let w (i : Fin n) := q i / ‖x - point o u (s i)‖^3
  have hw (i : Fin n) : 0 < w i := by
    apply div_pos (hq i)
    apply pow_pos
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hx0 ⟨i,e.symm⟩))
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have htotal : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  change ∑ i, w i • (x - (o + s i • u)) = 0 at hforce
  simp only [sub_add_eq_sub_sub, smul_sub, smul_smul, Finset.sum_sub_distrib,
    ← Finset.sum_smul, sub_eq_zero] at hforce
  refine ⟨(∑ i, w i * s i) / (∑ i, w i), ?_⟩
  have eq := congrArg (fun v : Space => (∑ i, w i)⁻¹ • v) hforce
  simp only [smul_sub, smul_smul, inv_mul_cancel₀ htotal.ne', one_smul] at eq
  change x = o + _ • u
  rw [div_eq_inv_mul]
  rw [← eq]
  abel

/-- At a regular point on the line, the canonical three-dimensional equation is
exactly the vanishing of the signed scalar field. -/
theorem axial_equilibrium_iff {n : ℕ} (q s : Fin n → ℝ) (o u : Space) (hu : ‖u‖ = 1)
    (t : ℝ) (ht : ∀ i, t ≠ s i) :
    point o u t ∈ equilibria q (fun i => point o u (s i)) ↔ lineField q s t = 0 := by
  have hu0 : u ≠ 0 := by intro e; simp [e] at hu
  have hr : point o u t ∉ Set.range (fun i => point o u (s i)) := by
    rintro ⟨i,hi⟩
    have e : (t - s i) • u = 0 := by
      rw [← point_sub o u (s i) t]
      exact sub_eq_zero.mpr hi.symm
    exact ht i (sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right hu0))
  rw [mem_equilibria_iff, and_iff_right hr]
  simp only [point_sub, norm_smul, Real.norm_eq_abs, hu, mul_one, smul_smul]
  rw [← Finset.sum_smul, smul_eq_zero, or_iff_left hu0]
  unfold lineField
  simp only [div_mul_eq_mul_div]

#print axioms Arxiv.«2607.27197».CollinearMaxwell.point_sub
#print axioms Arxiv.«2607.27197».CollinearMaxwell.equilibrium_on_line
#print axioms Arxiv.«2607.27197».CollinearMaxwell.axial_equilibrium_iff
end Arxiv.«2607.27197».CollinearMaxwell
