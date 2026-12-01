import CunninghamJonesQuinticSignTransfer
import CunninghamJonesDiscriminantSignWitnesses
import CunninghamJonesQuinticOddSquareClasses
import CunninghamJonesQuinticPrimeParameters

/-! Shifted Jones quintic fields are jointly linearly disjoint at all
sufficiently late odd starts, including the possible four-letter factors. -/
namespace CunninghamChain.QuinticBanks
open Polynomial Finset Filter JonesJointFields JonesDiscriminantRank JonesRootLifts QuinticRunge
open scoped Classical
noncomputable section

theorem independent_symmetric_fields (f : ℕ → ℚ[X]) (A : Finset ℕ)
    (mon : ∀ i∈A,(f i).Monic) (pos : ∀ i∈A,0<(f i).natDegree)
    (group : ∀ i∈A,Nonempty ((f i).Gal ≃* Equiv.Perm (Fin 4)) ∨ Nonempty ((f i).Gal ≃* Equiv.Perm (Fin 5)))
    (ind : ∀ B⊆A,B.Nonempty → ¬IsSquare (∏ i∈B,(f i).discr)) :
    Function.Bijective (jointRestriction f A) ∧
      Module.finrank ℚ (∏ i∈A,f i).SplittingField=∏ i∈A,Module.finrank ℚ (f i).SplittingField := by
  obtain ⟨χ,ontoχ,all⟩ := quadratic_sign_witnesses f A mon pos ind
  have pn : (∏ i∈A,f i)≠0 := prod_ne_zero_iff.mpr (fun i hi => (mon i hi).ne_zero)
  let h (i : A) := Gal.restrictDvd (dvd_prod_of_mem f i.property)
  have w (i : A) : ∃ g,χ i (h i g)≠1 ∧ ∀ j,j≠i → χ j (h j g)=1 := by
    obtain ⟨g,hg⟩ := all (Pi.mulSingle i (-1))
    refine ⟨g,?_,?_⟩
    · have e : χ i (h i g)= -1 := (congrFun hg i).trans (Pi.mulSingle_eq_same ..)
      rw [e];decide
    · intro j ne
      exact (congrFun hg j).trans (Pi.mulSingle_eq_of_ne ne _)
  have bank := full_sign_bank h χ (fun i => symmetric_sign_data (χ i) (ontoχ i) (group i i.property))
    (fun i => Gal.restrictDvd_surjective _ pn) w univ
  have onto : Function.Surjective (jointRestriction f A) := by
    intro v
    obtain ⟨g,hg⟩ := bank (fun i => v i.val)
    exact ⟨g,funext fun j => congrFun hg ⟨j,mem_univ _⟩⟩
  have bij := And.intro (jointRestriction_injective f A pn) onto
  refine ⟨bij,?_⟩
  simp only [splitting_rank_eq_card]
  rw [Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_pi]
  exact prod_coe_sort A (fun i => Nat.card (f i).Gal)

theorem quintic_bank_criterion {t : ℕ} (odd : Odd t) (A : Finset ℕ)
    (ind : ∀ B⊆A,B.Nonempty → ¬IsSquare (∏ i∈B,actualDisc 5 t i)) :
    Function.Bijective (jointRestriction (rationalJones 5 t) A) ∧
      Module.finrank ℚ (∏ k∈A,rationalJones 5 t k).SplittingField=
      ∏ k∈A,(if hasRoot (t+2*k) 5 then 24 else 120) := by
  classical
  have sh := rational_shape (n:=5) (by decide) t
  have os (i : ℕ) : Odd (t+2*i) := odd.add_even (even_two.mul_right _)
  have gr (i : ℕ) := quintic_groups (os i)
  have group (i : ℕ) (_ : i∈A) : Nonempty ((rationalJones 5 t i).Gal ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty ((rationalJones 5 t i).Gal ≃* Equiv.Perm (Fin 5)) :=
    (em (hasRoot (t+2*i) 5)).imp (gr i).1 (gr i).2
  obtain ⟨full,degree⟩ := independent_symmetric_fields _ A (fun i _ => (sh i).1)
    (fun i _ => (sh i).2.1.trans_gt (by decide)) group (by
      intro B sub ne
      simp only [(sh _).2.2,←Int.cast_prod,Rat.isSquare_intCast_iff]
      exact ind B sub ne)
  exact ⟨full,degree.trans (prod_congr rfl (fun i _ => quintic_splitting_degree (os i)))⟩

theorem eventual_joint_quintics (A : Finset ℕ) :
    ∀ᶠ t : ℕ in atTop,Odd t →
      Function.Bijective (jointRestriction (rationalJones 5 t) A) ∧
      Module.finrank ℚ (∏ k∈A,rationalJones 5 t k).SplittingField=
      ∏ k∈A,(if hasRoot (t+2*k) 5 then 24 else 120) := by
  filter_upwards [all_quintic_square_classes A] with t free
  exact fun odd => quintic_bank_criterion odd A (free odd)

#print axioms independent_symmetric_fields
#print axioms quintic_bank_criterion
#print axioms eventual_joint_quintics
end
end CunninghamChain.QuinticBanks
