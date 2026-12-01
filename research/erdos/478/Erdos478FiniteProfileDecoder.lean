import Erdos478FactorialProfileIntervals
import Erdos478SubcubeObservationScale

/-! A finite decoder takes just the prime and its short count vector.
Its output is a singleton containing the full occupied multiplicity multiset. -/
namespace Erdos478.ProfileRecovery
open Finset FiberLogSurvival BirthdayBounds
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem free_congr (V : Finset α) {f g : α → β} (agree : ∀ x∈V,f x=g x) (k : ℕ) :
    collisionFree V f k=collisionFree V g k := by
  ext J
  simp only [collisionFree,mem_filter]
  refine and_congr_right fun mem ↦ ?_
  have eq : Set.EqOn f g (J : Set α) := fun x hx ↦ agree x ((mem_powersetCard.mp mem).1 hx)
  exact ⟨fun hf ↦ hf.congr eq,fun hg ↦ hg.congr eq.symm⟩

def liftLabels {p : ℕ} (labels : Fin p → Fin p) (i : ℕ) : ℕ :=
  if h : i<p then (labels ⟨i,h⟩).val else 0

noncomputable def observedProfile (p : ℕ) (k : Fin (observationEnd p+1)) : ℕ :=
  (collisionFree (Ico 1 p) (fun i : ℕ ↦ i.factorial%p) k.val).card

noncomputable def compatibleLabels (p : ℕ) (counts : Fin (observationEnd p+1) → ℕ) :=
  univ.filter fun labels : Fin p → Fin p ↦ ∀ k : Fin (observationEnd p+1),
    (collisionFree (Ico 1 p) (liftLabels labels) k.val).card=counts k

noncomputable def decodedProfiles (p : ℕ) (counts : Fin (observationEnd p+1) → ℕ) : Finset (Multiset ℕ) :=
  (compatibleLabels p counts).image fun labels ↦
    let g := liftLabels labels
    histogram (Ico 1 p) g ((Ico 1 p).image g)

theorem compatible_realization (p : ℕ) (prime : p.Prime) : (compatibleLabels p (observedProfile p)).Nonempty := by
  let a (x : Fin p) : Fin p := ⟨x.val.factorial%p,Nat.mod_lt _ prime.pos⟩
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro k
  change (collisionFree _ (liftLabels a) _).card=(collisionFree _ (fun i : ℕ ↦ i.factorial%p) _).card
  congr 1
  exact free_congr _ (fun x hx ↦ by simp [liftLabels,(mem_Ico.mp hx).2,a]) _

theorem exact_profile_decoder {p : ℕ} (prime : p.Prime) :
    let V := Ico 1 p
    let f := fun i : ℕ ↦ i.factorial%p
    decodedProfiles p (observedProfile p)={histogram V f (V.image f)} := by
  let V := Ico 1 p
  let f (i : ℕ) := i.factorial%p
  have vs : V.card=p-1 := by simp [V]
  have size := (scale_bracket prime.pos).2.le
  have all (a : Fin p → Fin p) (ha : a∈compatibleLabels p (observedProfile p)) :
      histogram V (liftLabels a) (V.image (liftLabels a))=histogram V f (V.image f) := by
    apply Eq.symm
    apply canonical_histogram prime (j:=scaleIndex p+1) (by omega) V _ vs
    intro k hk
    exact ((mem_filter.mp ha).2 ⟨k,Nat.lt_succ_of_le hk⟩).symm
  apply eq_singleton_iff_unique_mem.mpr
  obtain ⟨a,ha⟩ := compatible_realization p prime
  refine ⟨mem_image.mpr ⟨a,ha,all a ha⟩,?_⟩
  intro B hb
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
  exact all g hg

noncomputable def decodedImageSize (p : ℕ) (counts : Fin (observationEnd p+1) → ℕ) : ℕ :=
  ∑ H∈decodedProfiles p counts,H.card

theorem exact_image_size {p : ℕ} (prime : p.Prime) :
    decodedImageSize p (observedProfile p)=((Ico 1 p).image (fun i : ℕ ↦ i.factorial%p)).card := by
  rw [decodedImageSize,exact_profile_decoder prime,sum_singleton]
  exact Multiset.card_map ..

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.free_congr
#print axioms Erdos478.ProfileRecovery.liftLabels
#print axioms Erdos478.ProfileRecovery.observedProfile
#print axioms Erdos478.ProfileRecovery.compatibleLabels
#print axioms Erdos478.ProfileRecovery.decodedProfiles
#print axioms Erdos478.ProfileRecovery.compatible_realization
#print axioms Erdos478.ProfileRecovery.exact_profile_decoder
#print axioms Erdos478.ProfileRecovery.decodedImageSize
#print axioms Erdos478.ProfileRecovery.exact_image_size
