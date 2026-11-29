import CunninghamSameSeedLocal
import CunninghamExactAffineMasks

/-! Necessity and sufficiency under the pinned Dickson formulation for exact finite patterns. -/
namespace CunninghamChain.SameSeedPatterns
open Finset

def Realizes (p : ℕ) (T F : Finset Site) : Prop :=
  (∀ w∈T, (term p w).Prime) ∧ ∀ w∈F, ¬(term p w).Prime

private theorem three_cases (x : ZMod 3) : x=0 ∨ x=1 ∨ x=-1 := by
  decide +revert

theorem parity_necessary {p : ℕ} (big : 3<p) (prime : p.Prime)
    (T : Finset Site) (good : ∀ w∈T,(term p w).Prime) : EvenSide T true ∨ EvenSide T false := by
  have avoid (w : Site) (hw : w∈T) : (term p w : ZMod 3)≠0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (good w hw)).mp
      ((ZMod.natCast_eq_zero_iff ..).mp zero)
    have le := term_lower p (by omega) w
    omega
  have oddpow {i : ℕ} (odd : Odd i) : (2:ZMod 3)^i=-1 := by
    rw [show (2:ZMod 3)=-1 by decide,odd.neg_one_pow]
  rcases three_cases (p:ZMod 3) with zero | one | neg
  · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp
      ((ZMod.natCast_eq_zero_iff ..).mp zero)
    omega
  · left
    intro i hi
    by_contra h
    apply avoid (true,i) hi
    change (firstKindTerm p i : ZMod 3)=0
    rw [PairedFixedDivisor.first_mod,one,oddpow (Nat.not_even_iff_odd.mp h)]
    decide
  · right
    intro i hi
    by_contra h
    apply avoid (false,i) hi
    change (secondKindTerm p i : ZMod 3)=0
    rw [PairedFixedDivisor.second_mod (by omega : 0<p),neg,oddpow (Nat.not_even_iff_odd.mp h)]
    decide

/-- Both labelled zero sites are the seed. Mixed odd prime sites on opposite
sides are the only obstruction to exact finite prime/composite prescriptions. -/
theorem exact_patterns_iff (hD : type_of% @PrimeTuplesConjecture.prime_tuples_conjecture)
    (T F : Finset Site) (apart : Disjoint T F) (first : (true,0)∈T) (second : (false,0)∈T) :
    {p : ℕ | Realizes p T F}.Infinite ↔ EvenSide T true ∨ EvenSide T false := by
  classical
  constructor
  · intro hi
    obtain ⟨p,hp,big⟩ := hi.exists_gt 3
    have good := hp.1
    have prime : p.Prime := by simpa [term,firstKindTerm] using good (true,0) first
    exact parity_necessary big prime T good
  · intro side
    let e : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let w (j : Fin T.card) : Site := (e j).val
    have hk : 2≤T.card := one_lt_card.mpr
      ⟨(true,0),first,(false,0),second,by decide⟩
    have adm (q : ℕ) (prime : q.Prime) : ∃ n : ℕ, ∀ j, ¬q∣slope (w j)*n+intercept (w j) := by
      obtain ⟨n,hn⟩ := locally_admissible T side q prime
      exact ⟨n,fun j => hn _ (e j).property⟩
    have sep (v : Site) (hv : v∈F) (j : Fin T.card) :
        slope v*intercept (w j)≠slope (w j)*intercept v := by
      intro he
      rcases proportional_sites v (w j) he with eq | ⟨hz,_⟩
      · exact disjoint_left.mp apart (eq ▸ (e j).property) hv
      · obtain ⟨b,i⟩ := v
        change i=0 at hz
        subst i
        cases b
        · exact disjoint_left.mp apart second hv
        · exact disjoint_left.mp apart first hv
    have inf := exact_affine_mask hD hk (slope ∘ w) (intercept ∘ w)
      (fun _ => by unfold slope;dsimp;positivity) adm F slope intercept
      (fun _ _ => by unfold slope;positivity) sep
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨n,hn,large⟩ := inf.exists_gt B
    refine ⟨n+1,⟨?_,?_⟩,by omega⟩
    · intro v hv
      obtain ⟨j,hj⟩ := e.surjective ⟨v,hv⟩
      have eq : w j=v := congrArg Subtype.val hj
      simpa [affine_term,Function.comp_def,eq] using hn.1 j
    · intro v hv
      simpa [affine_term] using hn.2 v hv

#print axioms parity_necessary
#print axioms exact_patterns_iff
end CunninghamChain.SameSeedPatterns
