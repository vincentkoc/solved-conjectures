import HosoyaSplitFiniteEulerProduct
import HosoyaSplitFiniteDivisorUpper
import HosoyaOddInfiniteProduct

/-! Taking the finite conductor boxes to the split part of the Stephens product. -/
namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset Filter Topology OddHosoyaAction PrimaryObstructions
open scoped Classical
noncomputable section

abbrev stephens : ℝ := ∏' p : Nat.Primes, (1-fullMass p.val)

theorem at_full_depth (S : Finset Nat.Primes) (h2 : pTwo∈S) (h5 : pFive∈S) (h11 : pEleven∈S) :
    Tendsto (fun k => fieldSum S (k+1)) atTop (𝓝 (mass S h2 h5 h11 fullMass)) := by
  simp only [finite_product S h2 h5 h11,mass]
  have h (p : ℕ) (hp : p.Prime) : Tendsto (fun k => 1-truncMass p (k+1)) atTop (𝓝 (1-fullMass p)) :=
    tendsto_const_nhds.sub ((truncMass_tendsto hp).comp (tendsto_add_atTop_nat 1))
  have two := h 2 Nat.prime_two
  have five := h 5 (by decide)
  have eleven := h 11 (by decide)
  apply Filter.Tendsto.mul
  · exact (((tendsto_const_nhds.mul five).sub_const 1).div_const 2).mul
      ((eleven.div_const 2).add (((tendsto_const_nhds.mul two).sub_const (5/4)).mul
        ((tendsto_const_nhds.mul eleven).sub_const 1)))
  · exact tendsto_finsetProd _ (fun l _ => h (prime S l) l.val.property)

theorem full_value (S : Finset Nat.Primes) (h2 : pTwo∈S) (h5 : pFive∈S) (h11 : pEleven∈S) :
    mass S h2 h5 h11 fullMass=(712671/1569610:ℝ)*∏ l∈S,(1-fullMass l.val) := by
  let a : S := ⟨pTwo,h2⟩
  let b : S := ⟨pFive,h5⟩
  let c : S := ⟨pEleven,h11⟩
  have ba : b≠a := fun h => (by decide : (5:ℕ)≠2) (congrArg (prime S) h)
  have ca : c≠a := fun h => (by decide : (11:ℕ)≠2) (congrArg (prime S) h)
  have cb : c≠b := fun h => (by decide : (11:ℕ)≠5) (congrArg (prime S) h)
  rw [←prod_coe_sort S (fun l : Nat.Primes => 1-fullMass l.val)]
  rw [prod_three a b c ba ca cb (fun l => 1-fullMass (prime S l))]
  unfold mass
  change _ = (712671/1569610:ℝ)*((1-fullMass 2)*(1-fullMass 5)*(1-fullMass 11)*_)
  norm_num [fullMass]
  ring

theorem stephens_converges : HasProd (fun p : Nat.Primes => 1-fullMass p.val) stephens := by
  let F := fun p : Nat.Primes => 1-fullMass p.val
  let S := {p : Nat.Primes | Odd p.val}
  have eq : Sᶜ={pTwo} := by
    ext p
    change ¬Odd p.val ↔ p=pTwo
    constructor
    · exact fun no => Subtype.ext (by by_contra ne; exact no (p.property.odd_of_ne_two ne))
    · rintro rfl; decide
  have odd : HasProd (F ∘ (↑) : S → ℝ) _ := odd_product_converges
  have even : HasProd (F ∘ (↑) : (Sᶜ : Set Nat.Primes) → ℝ) (F pTwo) := by
    rw [eq]; exact hasProd_singleton pTwo F
  exact (odd.mul_compl even).multipliable.hasProd

theorem finite_box_below {c : ℝ} (hc : (712671/1569610:ℝ)*stephens<c) :
    ∃ (S : Finset Nat.Primes) (k : ℕ), fieldSum S (k+1)<c := by
  have lim : Tendsto (fun S : Finset Nat.Primes => (712671/1569610:ℝ)*(∏ p∈S,(1-fullMass p.val)))
      atTop (𝓝 ((712671/1569610:ℝ)*stephens)) := tendsto_const_nhds.mul stephens_converges
  obtain ⟨S,hs,mem⟩ := ((lim.eventually_lt_const hc).and (eventually_ge_atTop ({pTwo,pFive,pEleven}:Finset Nat.Primes))).exists
  have h2 : pTwo∈S := mem (by simp)
  have h5 : pFive∈S := mem (by simp)
  have h11 : pEleven∈S := mem (by simp)
  rw [←full_value S h2 h5 h11] at hs
  obtain ⟨k,hk⟩ := ((at_full_depth S h2 h5 h11).eventually_lt_const hs).exists
  exact ⟨S,k,hk⟩

theorem split_upper_of_pit (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem)
    {c : ℝ} (hc : (712671/1569610:ℝ)*stephens<c) :
    ∀ᶠ X : ℕ in atTop, share splitDivisor X<c := by
  obtain ⟨S,k,hk⟩ := finite_box_below hc
  exact finite_divisor_upper pit S (k+1) hk

#print axioms full_value
#print axioms finite_box_below
#print axioms split_upper_of_pit
end
end Arxiv.«2211.10788».HosoyaSplitDensity
