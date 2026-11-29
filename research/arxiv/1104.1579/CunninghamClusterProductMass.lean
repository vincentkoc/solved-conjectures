import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! A first-moment bound for the loss in restricting a product weight to a simplex. -/
namespace CunninghamChain.ClusterMass
open MeasureTheory Finset
noncomputable section

def mass (h : ℝ→ℝ) {n : ℕ} (x : Fin n→ℝ) : ℝ := ∏ i, h (x i)

private def momentSite (h : ℝ→ℝ) {n : ℕ} (j i : Fin n) (v : ℝ) :=
  if i=j then v*h v else h v

private theorem site_product (h : ℝ→ℝ) {n : ℕ} (j : Fin n) (x : Fin n→ℝ) :
    (∏ i, momentSite h j i (x i))=x j*mass h x := by
  classical
  unfold mass
  rw [←prod_erase_mul _ _ (mem_univ j),←prod_erase_mul _ (fun i => h (x i)) (mem_univ j)]
  have e : (∏ i ∈ univ.erase j, momentSite h j i (x i)) = ∏ i ∈ univ.erase j, h (x i) :=
    prod_congr rfl (fun i hi => if_neg (ne_of_mem_erase hi))
  rw [e]; simp [momentSite]; ring

theorem integrate_mass (n : ℕ) (h : ℝ→ℝ) :
    (∫ x : Fin n→ℝ, mass h x) = (∫ u : ℝ, h u)^n := by
  simpa [mass] using (integral_fintype_prod_volume_eq_prod (fun _ : Fin n => h))

private theorem site_integrable {n : ℕ} (j : Fin n) {h : ℝ→ℝ}
    (gh : Integrable h) (mh : Integrable (fun u => u*h u)) :
    Integrable (fun x : Fin n→ℝ => x j*mass h x) := by
  simp_rw [←site_product]
  apply Integrable.fintype_prod
  intro i
  change Integrable (fun v : ℝ => if i=j then v*h v else h v)
  by_cases e : i=j
  · simpa only [if_pos e] using mh
  · simpa only [if_neg e] using gh

theorem coordinate_mass {n : ℕ} (j : Fin n) (h : ℝ→ℝ) :
    (∫ x : Fin n→ℝ, x j*mass h x) = (∫ u : ℝ, u*h u)*(∫ u : ℝ, h u)^(n-1) := by
  classical
  simp_rw [←site_product]
  rw [integral_fintype_prod_volume_eq_prod,←prod_erase_mul _ _ (mem_univ j)]
  have rem : (∏ i ∈ univ.erase j, ∫ u, momentSite h j i u) =
      ∏ _i ∈ univ.erase j, ∫ u, h u :=
    prod_congr rfl (fun i hi => by simp [momentSite,ne_of_mem_erase hi])
  rw [rem]
  simp [momentSite,mul_comm]

theorem total_moment {n : ℕ} {h : ℝ→ℝ} (gh : Integrable h) (mh : Integrable (fun u => u*h u)) :
    (∫ x : Fin n→ℝ, (∑ i, x i)*mass h x) = n*(∫ u : ℝ, u*h u)*(∫ u : ℝ, h u)^(n-1) := by
  simp_rw [sum_mul]
  rw [integral_finsetSum _ (fun j _ => site_integrable j gh mh)]
  simp only [coordinate_mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def halfSimplex (n : ℕ) : Set (Fin n→ℝ) := {x | (∀ i, 0≤x i) ∧ ∑ i, x i ≤ 1/2}

theorem measurable_halfSimplex (n : ℕ) : MeasurableSet (halfSimplex n) := by
  apply MeasurableSet.inter
  · change MeasurableSet {x : Fin n→ℝ | ∀ i, 0≤x i}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i : Fin n => measurableSet_le measurable_const (measurable_pi_apply i))
  · exact measurableSet_le (Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)) measurable_const

/-- A first moment bounds the mass outside the half-simplex without any variance estimate. -/
theorem half_mass_bound (n : ℕ) {h : ℝ→ℝ} (gh : Integrable h)
    (mh : Integrable (fun u => u*h u)) (hn : ∀ u, 0≤h u) (left : ∀ u<0, h u=0) :
    (∫ u, h u)^n - 2*(n*(∫ u, u*h u)*(∫ u, h u)^(n-1)) ≤
      ∫ x in halfSimplex n, mass h x := by
  classical
  have ig : Integrable (mass h : (Fin n→ℝ)→ℝ) := Integrable.fintype_prod (fun _ => gh)
  have im : Integrable (fun x : Fin n→ℝ => (∑ i, x i)*mass h x) := by
    simp_rw [sum_mul]
    exact integrable_finsetSum _ (fun j _ => site_integrable j gh mh)
  have comp (x : Fin n→ℝ) : mass h x-2*((∑ i, x i)*mass h x) ≤
      (halfSimplex n).indicator (mass h) x := by
    by_cases z : mass h x=0
    · by_cases hx : x∈halfSimplex n <;> simp [z,hx]
    have positive : ∀ i, 0≤x i := by
      intro i
      by_contra! b
      exact z (Finset.prod_eq_zero (mem_univ _) (left (x i) b))
    have nz : 0≤mass h x := prod_nonneg (fun i _ => hn _)
    by_cases hx : x∈halfSimplex n
    · rw [Set.indicator_of_mem hx]
      have sum := Finset.sum_nonneg (s:=univ) (fun i _ => positive i)
      nlinarith [mul_nonneg sum nz]
    · rw [Set.indicator_of_notMem hx]
      have sum : 1/2 < ∑ i, x i := lt_of_not_ge fun hle => hx ⟨positive,hle⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr sum.le) nz]
  have e := integral_mono (ig.sub (im.const_mul 2)) (ig.indicator (measurable_halfSimplex n)) comp
  simp only [Pi.sub_apply] at e
  rw [integral_sub ig (im.const_mul 2),integral_const_mul,integrate_mass,total_moment gh mh,
    integral_indicator (measurable_halfSimplex n)] at e
  exact e

#print axioms total_moment
#print axioms half_mass_bound
end
end CunninghamChain.ClusterMass
