import Green51SurvivingCharacterRanks
import Green51JointShearOmissionDensity

/-! # a rank bound on weighted reciprocal dependencies suffices -/

open scoped Pointwise

open Finset Filter Green51CompressedCubicRows Green51FibreBalance Green51CubicOmissions Green51QuarticGraphs Green51ReducedTrace
open scoped Classical Topology BigOperators

namespace Green51CubicRelationRanks

def respects {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    (u : I → K) (L : K →ₗ[F] (I → K)) (R : ℕ) : Prop :=
  ∀ S : Finset I,(∑ i∈S,(u i)⁻¹)=0 → (univ.image (fun h => ∑ i∈S,(L h) i/u i)).card ≤ 2^R

theorem relation_labels {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    (u b a : I → K) (L : K →ₗ[F] (I → K)) (R : ℕ) (small : respects u L R)
    (l : Module.Dual F (I → F)) (zero : Green51TwistedGraphs.coefficient (rightMap u b a) l=0) :
    (labelSet (scalarMap ((forms u).comp L) l)).card ≤ 2^R := by
  classical
  obtain ⟨S,rfl⟩ := all_subsets l
  rw [right_coefficient] at zero
  have eq : (⇑(scalarMap ((forms u).comp L) (subsetForm S)))=fun h => ∑ i∈S,(L h) i/u i :=
    funext (shear_coefficient u L S)
  simpa only [labelSet,eq] using small S zero

theorem relation_omissions (r k : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] (R m : ℕ → ℕ) (dim : ∀ n,Module.finrank F (K n)=m n)
    (odd : ∀ n,Algebra.trace F (K n) 1=1) (u a b : ∀ n,Fin k → K n) (c : ∀ n,ℕ → Fin k → K n)
    (L : ∀ n,K n →ₗ[F] (Fin k → K n)) (z : ∀ n,Fin k → K n)
    (small : ∀ n,respects (u n) (L n) (R n)) (gap : Tendsto (fun n => m n-R n*2^(r+3)) atTop atTop)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop,(1:ℝ)/2^k-ε <
      ((missed (family r (u n) (a n) (b n) (c n) (L n) (z n))).card:ℝ)/(Fintype.card (K n):ℝ)^2 := by
  classical
  let V := Fin k → F
  let _ : Finite (Module.Dual F V) := Finite.of_injective (fun l : Module.Dual F V => (l : V → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F V) := Fintype.ofFinite _
  have dual : Fintype.card (Module.Dual F V)=2^k := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    simp [V]
  have half : 0 < ε/2 := by positivity
  have near := relation_limit (V := V) r K R m dim
    (fun n j => reciprocalMap (u n) (c n j)) (fun n => (forms (u n)).comp (L n))
    (fun n => leftMap (u n) (b n) (a n)) (fun n => rightMap (u n) (b n) (a n)) (fun n => relation_labels _ _ _ _ _ (small n)) gap half
  rw [dual,Nat.cast_pow,Nat.cast_ofNat] at near
  have grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop := by
    apply tendsto_atTop_mono _ gap
    intro n
    rw [Module.card_eq_pow_finrank (K := F),dim n,ZMod.card]
    exact (Nat.sub_le _ _).trans Nat.lt_two_pow_self.le
  have frac := (tendsto_const_div_atTop_nhds_zero_nat ((k:ℝ)+1)).comp grow
  filter_upwards [near,frac.eventually_lt_const half] with n hn small
  change ((k:ℝ)+1)/(Fintype.card (K n):ℝ) < ε/2 at small
  change (1:ℝ)/2^k-ε/2 < Green51TwistedGraphs.mass (observed r (u n) (a n) (b n) (c n) (L n)) 0 at hn
  have lost := Green51CompressedCubicRows.scaled_omissions r (u n) (a n) (b n) (c n) (L n) (z n) (odd n)
  rw [Fintype.card_fin] at lost
  linarith

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.relation_labels
#print axioms Green51CubicRelationRanks.relation_omissions
