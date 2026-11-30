import Green51UniformMatchingMoments
import Green51PairedMomentScaling
import Green51UniformPoissonInversion

/-! # Poisson limits for representations of a specified nonzero sum -/

open scoped Pointwise

open Finset Filter Real Green53BasisHoles Green51PopularLayers Green51BalancedOmissions
namespace Green51SlicePoissonHistogram
open scoped Classical Topology
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def point_probability (n s : ℕ) (a : Cube n) (j : ℕ) : ℝ :=
  (((Ω n s).filter fun A => (representatives A a).card/2=j).card:ℝ)/((2^n).choose s:ℝ)

theorem direction_probability (d s : ℕ→ℕ) (a : ∀ k, Cube (d k)) (gd : Tendsto d atTop atTop)
    (gs : Tendsto s atTop atTop) (usable : ∀ᶠ k in atTop, s k≤2^(d k) ∧ a k≠0)
    {lam : ℝ} (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) (j : ℕ) :
    Tendsto (fun k => point_probability (d k) (s k) (a k) j) atTop
      (𝓝 (lam^j/j.factorial*exp (-lam))) := by
  let M (k : ℕ) := 2^(d k-1)
  have gm : Tendsto M atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(tendsto_atTop.mp gd) (b+1)] with k hk
    exact (show b≤d k-1 by omega).trans (Nat.lt_two_pow_self.le)
  have twice : ∀ᶠ k in atTop, 2^(d k)=2*M k := by
    filter_upwards [(tendsto_atTop.mp gd) 1] with k hk
    rw [show d k=(d k-1)+1 by omega] at *
    simp [M,pow_succ,mul_comm]
  have rate : Tendsto (fun k => (s k:ℝ)^2/(4*(M k:ℝ))) atTop (𝓝 lam) := by
    apply mass.congr'
    filter_upwards [twice] with k eq
    have cast : (2:ℝ)^(d k)=2*(M k:ℝ) := by exact_mod_cast eq
    rw [cast];ring
  let f (k : ℕ) (A : ↥(Ω (d k) (s k))) := (representatives A.val (a k)).card/2
  have moments (r : ℕ) : Tendsto (fun k => finite_mean (fun A => ((f k A).choose r:ℝ))) atTop
      (𝓝 (lam^r/(r.factorial:ℝ))) := by
    apply (paired_scaling M s gm gs rate r).congr'
    filter_upwards [usable,twice,(tendsto_atTop.mp gs) (2*r)] with k hs eq large
    have raw := direction_moment hs.2 (by simpa [Cube] using hs.1) r large
    simpa [f,Cube,eq] using raw.symm
  have point := point_law_of_moments f lam moments j
  apply point.congr'
  exact Eventually.of_forall fun k => by
    dsimp only [f,point_probability]
    simpa [Cube] using (slice_event_mean (n:=d k) (s:=s k) (fun A => (representatives A (a k)).card/2=j))

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.point_probability
#print axioms Green51SlicePoissonHistogram.direction_probability
