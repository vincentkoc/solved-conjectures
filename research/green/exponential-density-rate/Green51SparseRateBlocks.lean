import Green51MovingExponentialDensity
import Green50RandomImages

/-! # Finite random-image bounds approaching the square-root cardinality threshold -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles
namespace Green51ExponentialDensityRate
open scoped Classical
local notation "F" => ZMod 2

noncomputable def sparse_slope (b : ℕ) := (((b:ℝ)+1)/(2*b+1))*Real.log 2

theorem slope_positive (b : ℕ) : 0< sparse_slope b := by unfold sparse_slope;positivity

theorem sparse_weight (b s : ℕ) : weight (sparse_slope b) ((2*b+1)*s)=
    (2:ℝ)^(b*s)/2^((2*b+1)*s) := by
  have den : (2*(b:ℝ)+1)≠0 := by positivity
  have eqn : -(sparse_slope b)*(((2*b+1)*s:ℕ):ℝ)=
      ((b*s:ℕ):ℝ)*Real.log 2-(((2*b+1)*s:ℕ):ℝ)*Real.log 2 := by
    unfold sparse_slope;push_cast;field_simp;ring
  rw [weight,eqn,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem dimension_of_direction_bound {n k : ℕ} {A : Finset (Cube n)}
    (flat : ∀ (W : Submodule F (Cube n)) (x : Cube n),x +ᵥ (W:Set (Cube n))⊆↑(A+A) → Module.finrank F W<k) :
    maxCosetDim F (Cube n) (↑(A+A):Set _)≤k := by
  rw [maxCosetDim]
  refine csSup_le ?_ ?_
  · exact ⟨0,⊥,by simp,by simp⟩
  rintro _ ⟨V,sub,rfl⟩
  by_cases vx : ∃ v,v∈V
  · obtain ⟨v,hv⟩ := vx
    apply (flat V.direction v ?_).le
    rintro _ ⟨x,hx,rfl⟩
    apply sub
    simpa [vadd_eq_add,add_comm] using AffineSubspace.vadd_mem_of_mem_direction hx hv
  · have bot : V=⊥ := by ext x;simp only [AffineSubspace.notMem_bot,iff_false];exact fun h => vx ⟨x,h⟩
    rw [bot,AffineSubspace.direction_bot,finrank_bot]
    exact Nat.zero_le _

theorem sparse_block_bound (b : ℕ) : ∃ k : ℕ,∀ᶠ s : ℕ in atTop,
    Green51.guaranteedMaxCosetDim ((2*b+1)*s) (weight (sparse_slope b) ((2*b+1)*s)) ≤ k := by
  obtain ⟨k,start,ex⟩ := Green50RandomImages.sparse_examples 2 b (by decide)
  refine ⟨k,eventually_atTop.mpr ⟨start,?_⟩⟩
  intro s hs
  obtain ⟨A,sz,flat⟩ := ex s hs
  have den : (A.dens:ℝ)=weight (sparse_slope b) ((2*b+1)*s) := by
    rw [sparse_weight,nnratCast_dens,sz];simp [Green50Downsets.Cube,Fintype.card_pi]
  apply (finite_bound A den.symm.le).trans
  exact dimension_of_direction_bound (fun W x within => flat W x (by simpa only [two_nsmul] using within))

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.sparse_slope
#print axioms Green51ExponentialDensityRate.slope_positive
#print axioms Green51ExponentialDensityRate.sparse_weight
#print axioms Green51ExponentialDensityRate.sparse_block_bound
#print axioms Green51ExponentialDensityRate.dimension_of_direction_bound
