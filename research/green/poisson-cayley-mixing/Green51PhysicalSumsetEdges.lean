import Green51PoissonCayleyMixing
import Green51SliceSumsetDensity

/-! # Mixing of ordinary binary sumset edges between any two vertex sets -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51SlicePoissonHistogram
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

def sumset_edges {n : ℕ} (A U V : Finset (Cube n)) : ℕ :=
  ((U×ˢ V).filter fun p => p.1+p.2∈A+A).card

theorem physical_zero {n : ℕ} (A U V : Finset (Cube n)) (large : 2≤A.card) :
    rect_event A U V {0}=area U V-(sumset_edges A U V:ℝ)/((2:ℝ)^n)^2 := by
  classical
  let D := U×ˢ V
  let E := D.filter fun p => p.1+p.2∈A+A
  have eq : (U×ˢ V).filter (fun p => (Green51PopularLayers.representatives A (p.1+p.2)).card/2∈({0}:Finset ℕ))=D\E := by
    ext x;simp [D,E,zero_iff A large];tauto
  have sub : E⊆D := filter_subset ..
  rw [event_pairs,eq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sub_div,area]
  simp [D,E,sumset_edges]

noncomputable def edge_failures (n s : ℕ) (p ε : ℝ) : Finset (Finset (Cube n)) :=
  (Ω n s).filter fun A => ∃ U V : Finset (Cube n),
    ε≤|(sumset_edges A U V:ℝ)/((2:ℝ)^n)^2-area U V*p|

theorem edge_subset {n s : ℕ} (large : 2≤ s) (lam ε : ℝ) :
    edge_failures n s (1-exp (-lam)) ε⊆cut_failures n s lam ε := by
  intro A ha
  obtain ⟨mem,U,V,fail⟩ := mem_filter.mp ha
  have size := large.trans_eq (mem_powersetCard.mp mem).2.symm
  refine mem_filter.mpr ⟨mem,U,V,({0}:Finset ℕ),?_⟩
  rw [physical_zero A U V size,sum_singleton,poisson_mass]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
  rw [show area U V-(sumset_edges A U V:ℝ)/((2:ℝ)^n)^2-area U V*exp (-lam)=
    -((sumset_edges A U V:ℝ)/((2:ℝ)^n)^2-area U V*(1-exp (-lam))) by ring,abs_neg]
  exact fail

theorem sumset_mixing (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k => ((edge_failures (d k) (s k) (1-exp (-lam)) ε).card:ℝ)/
      ((2^(d k)).choose (s k):ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (Green51PoissonCayleyMixing.original d s gd gs room hl mass ep)
  · exact Eventually.of_forall fun k => by positivity
  filter_upwards [(tendsto_atTop.mp gs) 2] with k sz
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (edge_subset (n:=d k) sz lam ε)) (by positivity)

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.sumset_edges
#print axioms Green51PoissonCayleyMixing.physical_zero
#print axioms Green51PoissonCayleyMixing.edge_failures
#print axioms Green51PoissonCayleyMixing.edge_subset
#print axioms Green51PoissonCayleyMixing.sumset_mixing
