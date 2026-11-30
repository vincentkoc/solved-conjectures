import Green51SlicePoissonHistogram
import Green51ComplementaryMultiplicities

/-! # The usual sumset and the zero class of the representation histogram -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51PopularLayers
namespace Green51SlicePoissonHistogram
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

theorem zero_iff {n : ℕ} (A : Finset (Cube n)) (large : 2≤A.card) (a : Cube n) :
    (representatives A a).card/2=0 ↔ a∉A+A := by
  rw [←Green51AffineMultiplicity.one_pair]
  by_cases zero : a=0
  · subst a
    have eq : representatives A 0=A := by simp [representatives]
    rw [eq];omega
  · obtain ⟨_,e,step,_⟩ := Green51TypicalGraphDoubles.additive_chart zero
    rw [representatives_twice e a step]
    omega

theorem sumset_atom {n : ℕ} (A : Finset (Cube n)) (large : 2≤A.card) :
    empirical_event A {0}=1-((A+A).card:ℝ)/(2:ℝ)^n := by
  classical
  have eq : univ.filter (fun a : Cube n => (representatives A a).card/2∈({0}:Finset ℕ))=(A+A)ᶜ := by
    ext a;simp [zero_iff A large]
  rw [empirical_event,eq,card_compl,Nat.cast_sub (card_le_univ _)]
  have N : (2:ℝ)^n≠0 := by positivity
  simp [Cube,sub_div,div_self N]

noncomputable def sumset_failures (n s : ℕ) (lam ε : ℝ) : Finset (Finset (Cube n)) :=
  (Ω n s).filter fun A => ε≤|((A+A).card:ℝ)/(2:ℝ)^n-(1-exp (-lam))|

theorem sumset_density (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop, s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k => ((sumset_failures (d k) (s k) lam ε).card:ℝ)/((2^(d k)).choose (s k):ℝ))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (original d s gd gs room hl mass ep)
  · exact Eventually.of_forall fun k => by positivity
  filter_upwards [(tendsto_atTop.mp gs) 2] with k hk
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show sumset_failures (d k) (s k) lam ε⊆atypical (d k) (s k) lam ε from by
    intro A hA
    obtain ⟨mem,bad⟩ := mem_filter.mp hA
    have large : 2≤A.card := hk.trans_eq (mem_powersetCard.mp mem).2.symm
    refine mem_filter.mpr ⟨mem,({0}:Finset ℕ),?_⟩
    rw [sumset_atom A large,sum_singleton,poisson_mass]
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
    rw [show 1-((A+A).card:ℝ)/(2:ℝ)^(d k)-exp (-lam)=
      (1-exp (-lam))-((A+A).card:ℝ)/(2:ℝ)^(d k) by ring,abs_sub_comm]
    exact bad)

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.zero_iff
#print axioms Green51SlicePoissonHistogram.sumset_atom
#print axioms Green51SlicePoissonHistogram.sumset_failures
#print axioms Green51SlicePoissonHistogram.sumset_density
