import Erdos478ExactHighGapMarginals

/-! Exact probabilities of all factorial collision counts for prime gaps
with a certified symmetric action. The finite counting formula uses the
derangements on the complement of the fixed points. -/

namespace Erdos478.FrobeniusCertificates
open Finset Equiv Filter Topology FrobeniusCounts LowGapAction GapSieve GapDensity SplittingDensity
open scoped Classical
noncomputable section

theorem support_ofSubtype_iff_derangement {X : Type*} [Fintype X] [DecidableEq X] (T : Finset X) (g : Perm T) :
    (Perm.ofSubtype g).support=T ↔ g∈derangements T := by
  constructor
  · intro eq x
    have hx : x.val∈(Perm.ofSubtype g).support := by rw [eq];exact x.property
    have ne := Perm.mem_support.mp hx
    rw [Perm.ofSubtype_apply_of_mem g x.property] at ne
    exact fun he ↦ ne (congrArg Subtype.val he)
  · intro h
    ext x
    rw [Perm.mem_support]
    by_cases hx : x∈T
    · rw [Perm.ofSubtype_apply_of_mem g hx]
      exact iff_of_true (fun eq ↦ h ⟨x,hx⟩ (Subtype.ext eq)) hx
    · rw [Perm.ofSubtype_apply_of_not_mem g hx]
      simp [hx]

theorem support_fiber_card {X : Type*} [Fintype X] [DecidableEq X] (T : Finset X) :
    (univ.filter fun g : Perm X ↦ g.support=T).card=numDerangements T.card := by
  classical
  let f (h : derangements T) : {g : Perm X // g.support=T} :=
    ⟨Perm.ofSubtype h.val,(support_ofSubtype_iff_derangement T h.val).mpr h.property⟩
  have inj : Function.Injective f := fun a b e ↦ Subtype.ext (Perm.ofSubtype_injective (congrArg Subtype.val e))
  have sur : Function.Surjective f := by
    rintro ⟨g,eq⟩
    obtain ⟨h,hg⟩ := (Perm.mem_range_ofSubtype_iff (p:=fun x ↦ x∈T)).mpr
      (show (g.support : Set X)⊆Set.ofPred (fun x ↦ x∈T) by rw [eq];exact fun _ hx ↦ hx)
    exact ⟨⟨h,(support_ofSubtype_iff_derangement T h).mp (hg ▸ eq)⟩,Subtype.ext hg⟩
  have size := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [card_derangements_eq_numDerangements,Fintype.card_coe,Fintype.card_subtype] at size
  exact size.symm

theorem count_exact (k b : ℕ) (hb : b≤k) :
    (univ.filter fun g : Perm (Fin k) ↦ pointCount g=b).card=k.choose b*numDerangements (k-b) := by
  classical
  let sets := (univ : Finset (Fin k)).powersetCard (k-b)
  have rel (g : Perm (Fin k)) : pointCount g+g.support.card=k := by
    simpa [pointCount,Perm.support] using
      (card_filter_add_card_filter_not (s:=(univ : Finset (Fin k))) (fun x ↦ g x=x))
  have eq (g : Perm (Fin k)) : g.support∈sets ↔ pointCount g=b := by
    simp only [sets,mem_powersetCard,subset_univ,true_and]
    have h := rel g
    omega
  have count := sum_card_fiberwise_eq_card_filter univ sets (fun g : Perm (Fin k) ↦ g.support)
  simp_rw [eq] at count
  rw [←count]
  calc
    _ = ∑ _ ∈ sets,numDerangements (k-b) := by
      apply sum_congr rfl
      intro T ht
      rw [support_fiber_card T,(mem_powersetCard.mp ht).2]
    _ = k.choose b*numDerangements (k-b) := by
      simp [sets,Nat.choose_symm hb]

theorem exact_atom (pit : DegreeOnePrimeIdealTheorem) {k : ℕ} (prime : k.Prime) (cert : certifiedLength k)
    (b : ℕ) (hb : b≤k) :
    Tendsto (fun X ↦ fraction X (fun p ↦ (endpoints k p).card=b)) atTop
      (𝓝 (((k.choose b*numDerangements (k-b):ℕ):ℝ)/k.factorial)) := by
  have val : uniform (Perm (Fin k)) (fun g ↦ if pointCount g=b then (1:ℝ) else 0)=
      ((k.choose b*numDerangements (k-b):ℕ):ℝ)/k.factorial := by
    simp only [uniform,LinearMap.coe_mk,AddHom.coe_mk,sum_boole,Fintype.card_perm,Fintype.card_fin]
    rw [count_exact k b hb]
  rw [←val]
  convert! marginal_law pit prime cert (·=b) using 2
  congr!

#print axioms support_fiber_card
#print axioms count_exact
#print axioms exact_atom
end
end Erdos478.FrobeniusCertificates
