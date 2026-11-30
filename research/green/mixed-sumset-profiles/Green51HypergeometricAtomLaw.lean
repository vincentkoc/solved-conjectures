import Green51IncidenceSliceMoments
import Green51RectangularPoissonScaling
import Green51UniformPoissonInversion
import Green51RestrictedSamplingFibers

/-! # Limiting probabilities for exact intersection counts -/

open scoped Pointwise

open Finset Filter Topology Real Green51BalancedOmissions Green51ThinnedSumsetInterval
namespace Green51CrossSumProfiles

noncomputable def atom (N a b j : ℕ) : ℝ :=
  (a.choose j:ℝ)*((N-a).choose (b-j):ℝ)/(N.choose b:ℝ)

theorem marginal_exact {V : Type*} [DecidableEq V] {E X : Finset V} (inside : X⊆E) {b j : ℕ} (small : j≤b) :
    event_mean (fun B : ↥(E.powersetCard b) => (B.val∩X).card=j)=atom E.card X.card b j := by
  unfold atom
  rw [slice_event E b (fun B => (B∩X).card=j)]
  change ((occupation_slice E X b j).card:ℝ)/_=_
  rw [occupation_count inside small, card_sdiff_of_subset inside,Nat.cast_mul]

theorem marginal_limit (N a b : ℕ→ℕ) (gn : Tendsto N atTop atTop)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (room : ∀ᶠ k in atTop,a k≤N k ∧ b k≤N k) {lam : ℝ}
    (mass : Tendsto (fun k => (a k:ℝ)*b k/N k) atTop (𝓝 lam)) (j : ℕ) :
    Tendsto (fun k => atom (N k) (a k) (b k) j) atTop (𝓝 (lam^j/j.factorial*exp (-lam))) := by
  let f (k : ℕ) (B : ↥((range (N k)).powersetCard (b k))) := (B.val∩range (a k)).card
  have moments (r : ℕ) : Tendsto (fun k => finite_mean (fun B => ((f k B).choose r:ℝ))) atTop
      (𝓝 (lam^r/(r.factorial:ℝ))) := by
    apply (rectangular_scaling N a b gn ga gb mass r).congr'
    filter_upwards [room,(tendsto_atTop.mp gb) r] with k ok large
    have h := intersection_moment (E:=range (N k)) (X:=range (a k)) (range_mono ok.1) (by simpa using ok.2) r large
    simpa [f] using h.symm
  apply (point_law_of_moments f lam moments j).congr'
  filter_upwards [room,(tendsto_atTop.mp gb) j] with k ok small
  simpa [f] using marginal_exact (E:=range (N k)) (X:=range (a k)) (range_mono ok.1) small

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.atom
#print axioms Green51CrossSumProfiles.marginal_exact
#print axioms Green51CrossSumProfiles.marginal_limit
