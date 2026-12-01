import Green51LowerRankErrorLimits
import Green51UniformPoissonInversion

/-! # The Poisson point probabilities for uniform binary trace rows -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51BalancedOmissions
open scoped Classical Topology

namespace Green51SparseOrbitCounts

theorem mean_identity {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]
    (D : Finset (K×K)) (w : F) (n r : ℕ) :
    (r.factorial:ℝ)*finite_mean (fun u : Fin n → K×K => ((omitted D w u).card.choose r:ℝ)) =
      orderedMass D w n r := by
  classical
  have raw : (∑ u : Fin n → K×K,(r.factorial:ℝ)*((omitted D w u).card.choose r:ℝ)) =
      ∑ x∈distinctDraws D r,((passing x (fun _ => w)).card:ℝ)^n := by
    exact_mod_cast moment_count D w n r
  rw [finite_mean,←mul_div_assoc,mul_sum,raw,Finset.sum_div,orderedMass]
  apply sum_congr rfl
  intro x _
  simp [passingMass,Fintype.card_fun,div_pow]

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem critical_moments (D : (i : ℕ) → Finset (K i×K i)) (w : ℕ → F)
    (n : ℕ → ℕ) (ε : ℕ → ℝ) (lam : ℝ)
    (nz : ∀ i y,y∈D i → y≠0) (ep : ∀ i,0≤ε i)
    (pairs : ∀ i a,((pairRows (D i) a).card:ℝ)≤((D i).card:ℝ)^2*ε i)
    (scale : Tendsto (fun i => ((D i).card:ℝ)*rate (n i)) atTop (𝓝 lam))
    (rare : Tendsto (fun i => rate (n i)) atTop (𝓝 0)) (thin : Tendsto ε atTop (𝓝 0))
    (r : ℕ) :
    Tendsto (fun i => finite_mean (fun u : Fin (n i) → K i×K i =>
      ((omitted (D i) (w i) u).card.choose r:ℝ))) atTop (𝓝 (lam^r/(r.factorial:ℝ))) := by
  have lo := lower_rank_error scale rare r
  have full : Tendsto (fun i => fullMass (D i) (n i) r) atTop (𝓝 (lam^r)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ (scale.pow r)
      (fun i => (full_comparison (D i) r (n i)).1) (fun i => (full_comparison (D i) r (n i)).2)
    simpa only [sub_zero] using (scale.pow r).sub lo
  have rest := sparse_rank_error scale thin r
  have mom : Tendsto (fun i => orderedMass (D i) (w i) (n i) r) atTop (𝓝 (lam^r)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le full _
      (fun i => (moment_sandwich (D i) (nz i) (w i) (n i) r (ep i) (pairs i)).1)
      (fun i => (moment_sandwich (D i) (nz i) (w i) (n i) r (ep i) (pairs i)).2)
    simpa only [add_zero] using full.add rest
  have fac : (r.factorial:ℝ)≠0 := by positivity
  convert mom.div_const (r.factorial:ℝ) using 1
  funext i
  apply (eq_div_iff fac).mpr
  rw [mul_comm,mean_identity]

theorem full_point_law (D : (i : ℕ) → Finset (K i×K i)) (w : ℕ → F)
    (n : ℕ → ℕ) (ε : ℕ → ℝ) (lam : ℝ)
    (nz : ∀ i y,y∈D i → y≠0) (ep : ∀ i,0≤ε i)
    (pairs : ∀ i a,((pairRows (D i) a).card:ℝ)≤((D i).card:ℝ)^2*ε i)
    (scale : Tendsto (fun i => ((D i).card:ℝ)*rate (n i)) atTop (𝓝 lam))
    (rare : Tendsto (fun i => rate (n i)) atTop (𝓝 0)) (thin : Tendsto ε atTop (𝓝 0))
    (b : ℕ) :
    Tendsto (fun i => event_mean (fun u : Fin (n i) → K i×K i =>
      (omitted (D i) (w i) u).card=b)) atTop (𝓝 (lam^b/b.factorial*Real.exp (-lam))) :=
  point_law_of_moments _ lam (critical_moments D w n ε lam nz ep pairs scale rare thin) b

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.mean_identity
#print axioms Green51SparseOrbitCounts.critical_moments
#print axioms Green51SparseOrbitCounts.full_point_law
