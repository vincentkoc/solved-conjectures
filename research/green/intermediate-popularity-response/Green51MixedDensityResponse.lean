import Green51DensityPopularityValue
import Green51MixtureRounding
import Green51UniformHammingLoss

/-! # A uniform upper bound from Hamming and coordinate sections -/

open scoped Pointwise

open Finset Real Green50Downsets Green51PopularLayers Green51MixedHamming Green53ParityThreshold Module
open scoped Classical
namespace Green51DensityResponse

theorem mixed_row_profile {n m s K l r : ℕ} (dim : n=m+s) (parts : 2^s=m*K+l) (shape : m=2*r+2) :
    ∃ A : Finset (Cube n), 1/2-(A.dens:ℝ)=(l:ℝ)/(2:ℝ)^s*Green51HammingCapacity.central m ∧
      ∀ H : Submodule F (Cube n), n ≤ finrank F H+1 →
        ∃ z∈H,2*(representatives A z).card ≤ K*2^m := by
  refine ⟨input dim parts r,?_,hyperplane dim parts shape⟩
  have size := cardinality dim parts shape
  have eq : 2*((input dim parts r).card:ℝ)+(l:ℝ)*(m.choose (m/2):ℝ)=(2:ℝ)^n := by exact_mod_cast size
  rw [nnratCast_dens]
  simp only [Green50Downsets.Cube,Fintype.card_pi,Fintype.card_fin,ZMod.card,prod_const,card_univ,Nat.cast_pow,Nat.cast_ofNat]
  unfold Green51HammingCapacity.central
  have power : (2:ℝ)^n=2^m*2^s := by rw [←pow_add,←dim]
  have eq' := eq.trans power
  rw [power]
  field_simp; nlinarith only [eq']

theorem finite_upper {n m s r : ℕ} (dim : n=m+s) (shape : m=2*r+2) (fit : m ≤ 2^s) {ε : ℝ}
    (enough : (m:ℝ)*Green51HammingCapacity.central m ≤ ε*(2:ℝ)^s) :
    2*m*(value n ε:ℝ)/(2:ℝ)^n ≤ max 0 (1-ε/Green51HammingCapacity.central m)+(m:ℝ)/(2:ℝ)^s := by
  let c := Green51HammingCapacity.central m
  have pos : 0 < c := Green51MiddleMass.central_pos m
  have D : (m:ℝ) ≤ ε/c*(2^s:ℕ) := by
    push_cast
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    exact enough
  obtain ⟨K,l,parts,alloc,upper⟩ := round_allocation (by omega : 0 < m) fit D
  push_cast at alloc upper
  obtain ⟨A,size,bad⟩ := mixed_row_profile dim parts shape
  have density : 1/2-ε ≤ (A.dens:ℝ) := by
    change 1/2-(A.dens:ℝ)=l/(2:ℝ)^s*c at size
    have lo : (l:ℝ)/(2:ℝ)^s ≤ ε/c := (div_le_iff₀ (by positivity)).mpr alloc
    have bound := (le_div_iff₀ pos).mp lo
    linarith only [size,bound]
  obtain ⟨H,hh,good⟩ := at_value n ε A density
  obtain ⟨z,hz,low⟩ := bad H hh
  have rep : 2*(value n ε:ℝ) ≤ (K:ℝ)*2^m := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (good z hz)).trans low
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
  have power : (2:ℝ)^n=2^m*2^s := by rw [←pow_add,←dim]
  rw [power]
  have cancel : ((m:ℝ)/(2:ℝ)^s)*(2:ℝ)^s=m := div_mul_cancel₀ _ (by positivity)
  change _ ≤ (max 0 (1-ε/c)+_)*_
  nlinarith only [mul_le_mul_of_nonneg_left rep (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right upper (by positivity : (0:ℝ) ≤ 2^m),
    congrArg (fun x : ℝ => x*2^m) cancel]

end Green51DensityResponse

#print axioms Green51DensityResponse.mixed_row_profile
#print axioms Green51DensityResponse.finite_upper
