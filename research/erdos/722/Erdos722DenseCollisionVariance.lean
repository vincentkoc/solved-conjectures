import Erdos722DenseLabelledMoments
import Erdos722DenseUniformPairMean

/-! Express the mean and variance of the normalized collision count for an
actual partial Steiner family in terms of its two finite orbit censuses. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson RegularPoisson HigherRegularPacking RegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def scaledCount (D : Finset (Finset G)) (r k : ℕ) (g : Perm G) : ℝ :=
  (markedCount (orientedSources D) (regularPairTargets G k) g : ℝ) /
    (Fintype.card G:ℝ)^(denseDegree r k)

omit [Group G] in
private theorem source_shape {D : Finset (Finset G)} {k : ℕ} (uniform : ∀ A∈D, A.card=k) :
    orientedSources D ⊆ ambientPairs G k := by
  intro z hz
  obtain ⟨⟨a,b⟩,d,_⟩ := oriented_source_data D hz
  exact mem_ambientPairs.mpr ⟨uniform _ a, uniform _ b, d⟩

theorem scaled_count_mean (D : Finset (Finset G)) {r k : ℕ} (uniform : ∀ A∈D, A.card=k)
    (room : 2*k≤Fintype.card G) :
    finiteMean (scaledCount D r k) =
      markedMean (orientedSources D) (regularPairTargets G k) k k 0 / (Fintype.card G:ℝ)^(denseDegree r k) := by
  let v := Fintype.card G
  let P := orientedSources D
  let T := regularPairTargets G k
  let M := remainingOrbit v 0 k
  let y := (v:ℝ)^(denseDegree r k)
  let w := markedCount P T
  have valid : 0<M := orbit_positive (by omega)
  have mp : (M:ℝ)≠0 := by exact_mod_cast valid.ne'
  have fp : (v.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_pos v).ne'
  have fst : M*(∑ g : Perm G, w g)=P.card*T.card*v.factorial :=
    first_moment_exact k P T (source_shape uniform) (filter_subset ..)
  have realF : (M:ℝ)*(((∑ g : Perm G,w g):ℕ):ℝ)=(P.card:ℝ)*T.card*v.factorial := by exact_mod_cast fst
  have avg : (((∑ g : Perm G,w g):ℕ):ℝ)/(v.factorial:ℝ)=(P.card:ℝ)*T.card/M := by
    apply (div_eq_div_iff (by exact fp) mp).mpr
    simpa only [mul_comm (M:ℝ)] using realF
  have orb : pairOrbitCount v k k 0=M := by simp [pairOrbitCount,M,remainingOrbit]
  change finiteMean (fun g => (w g:ℝ)/y)=markedMean P T k k 0/y
  rw [normalized_count_mean, Fintype.card_perm, ←div_div, avg]
  simp only [markedMean, show Fintype.card G=v from rfl, orb]

theorem scaled_count_variance {r k : ℕ} (rank : 0<r) (rk : r≤k) (dense : k≤2*r)
    (D : Finset (Finset G)) (uniform : ∀ A∈D, A.card=k)
    (thin : ∀ A∈D, ∀ B∈D, A≠B → (A∩B).card<r) (large : 8*k≤Fintype.card G) :
    let v := Fintype.card G
    let f := scaledCount D r k
    let μ := finiteMean f
    finiteMean (fun g => (f g-μ)^2) ≤
      μ^2*((remainingOrbit v 0 k:ℝ)/remainingOrbit v (2*k) k-1) +
      (contactAllowance v (2*k) r k/(v:ℝ)^(denseDegree r k))*μ := by
  let v := Fintype.card G
  let P := orientedSources D
  let T := regularPairTargets G k
  have Mpos : 0<remainingOrbit v 0 k := orbit_positive (by dsimp [v];omega)
  have Npos : 0<remainingOrbit v (2*k) k := orbit_positive (by dsimp [v];omega)
  have fst := first_moment_exact k P T (source_shape uniform) (filter_subset ..)
  have sec := second_moment_bound rank rk dense D uniform thin large P T
    (fun z hz => (oriented_source_data D hz).1) (fun z hz => (oriented_source_data D hz).2.1)
    (fun _ hz => (mem_filter.mp hz).2)
  apply variance_from_counts (markedCount P T) Npos Mpos _ sec (pow_pos (by exact_mod_cast Fintype.card_pos : (0:ℝ)<v) _)
  simpa only [Fintype.card_perm] using fst

#print axioms scaledCount
#print axioms scaled_count_mean
#print axioms scaled_count_variance
end
end Erdos722.DenseRegularCollisions
