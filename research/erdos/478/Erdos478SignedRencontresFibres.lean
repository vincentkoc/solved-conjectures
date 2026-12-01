import Erdos478SignedDerangementDeterminant
import Erdos478ExactRencontresFrequencies

/-! The exact excess of even over odd permutations at a prescribed count. -/
namespace Erdos478.ParityResolved
open Equiv Finset FrobeniusCertificates LowGapAction
open scoped Classical
noncomputable section

/-- Extending a derangement by the identity specifies its support and preserves its sign. -/
theorem support_sign_sum {Y : Type*} [Fintype Y] [DecidableEq Y] (T : Finset Y) :
    (∑ g ∈ univ.filter (fun g : Perm Y ↦ g.support=T), (Perm.sign g : ℤ)) =
      (-1:ℤ)^T.card * (1-(T.card:ℤ)) := by
  let f (h : derangements T) : {g : Perm Y // g.support=T} :=
    ⟨Perm.ofSubtype h.val,(support_ofSubtype_iff_derangement T h.val).mpr h.property⟩
  have inj : Function.Injective f := fun a b e ↦ Subtype.ext (Perm.ofSubtype_injective (congrArg Subtype.val e))
  have sur : Function.Surjective f := by
    rintro ⟨g,hg⟩
    obtain ⟨h,eq⟩ := (Perm.mem_range_ofSubtype_iff (p:=fun x ↦ x∈T)).mpr
      (show (g.support : Set Y)⊆Set.ofPred (fun x ↦ x∈T) by rw [hg];exact fun _ h ↦ h)
    exact ⟨⟨h,(support_ofSubtype_iff_derangement T h).mp (eq ▸ hg)⟩,Subtype.ext eq⟩
  rw [sum_subtype (p:=fun g : Perm Y ↦ g.support=T) (univ.filter fun g : Perm Y ↦ g.support=T) (by simp) (fun g ↦ (Perm.sign g:ℤ))]
  have e := Fintype.sum_equiv (Equiv.ofBijective f ⟨inj,sur⟩)
    (fun h ↦ (Perm.sign h.val:ℤ)) (fun g ↦ (Perm.sign g.val:ℤ))
    (fun h ↦ by change (Perm.sign h.val:ℤ)=(Perm.sign (Perm.ofSubtype h.val):ℤ);rw [Perm.sign_ofSubtype])
  rw [←e]
  simpa using signed_derangements T

def signExcess (k b : ℕ) : ℤ :=
  (k.choose b : ℤ)*(-1:ℤ)^(k-b)*(1-((k-b:ℕ):ℤ))

theorem signed_rencontres (k b : ℕ) (hb : b≤k) :
    (∑ g ∈ univ.filter (fun g : Perm (Fin k) ↦ pointCount g=b), (Perm.sign g:ℤ)) =
      signExcess k b := by
  let sets := (univ : Finset (Fin k)).powersetCard (k-b)
  have eq (g : Perm (Fin k)) : g.support∈sets ↔ pointCount g=b := by
    have rel : pointCount g+g.support.card=k := by
      simpa [pointCount,Perm.support] using
        (card_filter_add_card_filter_not (s:=(univ : Finset (Fin k))) (fun x ↦ g x=x))
    simp only [sets,mem_powersetCard,subset_univ,true_and]
    omega
  have count := sum_fiberwise_eq_sum_filter univ sets (fun g : Perm (Fin k) ↦ g.support)
    (fun g ↦ (Perm.sign g:ℤ))
  simp_rw [eq] at count
  rw [←count]
  calc
    _ = ∑ _ ∈ sets,(-1:ℤ)^(k-b)*(1-((k-b:ℕ):ℤ)) := by
      apply sum_congr rfl
      intro T hT
      rw [support_sign_sum T,(mem_powersetCard.mp hT).2]
    _ = _ := by simp [sets,signExcess,Nat.choose_symm hb,mul_assoc]

#print axioms support_sign_sum
#print axioms signExcess
#print axioms signed_rencontres
end
end Erdos478.ParityResolved
