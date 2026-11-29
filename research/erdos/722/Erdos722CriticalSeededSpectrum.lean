import Erdos722CriticalPartialCompletion
import Erdos722SeededBlockPlacement
import Erdos722GlobalOverlapMoments

/-! Realize exactly j extra common blocks while preserving an arbitrary sparse point prescription. -/
namespace Erdos722.CriticalPrescriptions
open Finset Equiv GlobalOverlap PrescribedPacking
noncomputable section

def sourceHits {v : ℕ} (D K : Finset (Finset (Fin v))) (g : Perm (Fin v)) :=
  D.filter fun B => B.map g.toEmbedding ∈ K

theorem sourceHits_card {v : ℕ} (D K : Finset (Finset (Fin v))) (g : Perm (Fin v)) :
    (sourceHits D K g).card = common D K g := by
  have eq : (sourceHits D K g).image (map g.toEmbedding) = D.image (map g.toEmbedding) ∩ K := by
    ext B
    constructor
    · intro h
      obtain ⟨A,mem,rfl⟩ := mem_image.mp h
      obtain ⟨inD,inK⟩ := mem_filter.mp mem
      exact mem_inter.mpr ⟨mem_image_of_mem _ inD,inK⟩
    · intro h
      obtain ⟨inD,inK⟩ := mem_inter.mp h
      obtain ⟨A,hA,rfl⟩ := mem_image.mp inD
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,inK⟩,rfl⟩
  rw [common,← eq,card_image_of_injective _ (map_injective _)]

theorem critical_seeded_spectrum {v t : ℕ} {D K : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : K.IsBlockDesign t (2*t)) (ht : 0 < t)
    (U : Finset (Fin v)) (f : Perm (Fin v)) (j : ℕ) (big : 16*t^2 ≤ v)
    (place : let m := U.card + (2*t)*j; blockFactor t (2*t)*(m+(2*t)*m.choose t) < v)
    (room : 8*(U.card+(2*t)*j)*(2*t) ≤ v)
    (slack : let m := U.card + (2*t)*j; 4*packingFactor (2*t)*((t-1)*m+m.choose t) < v) :
    ∃ g : Perm (Fin v), (∀ x ∈ U, g x = f x) ∧
      common D K g = (matchedInside D K U f).card+j ∧
      matchedInside D K U f ⊆ sourceHits D K g ∧
      Set.Pairwise (↑(sourceHits D K g \ matchedInside D K U f) : Set (Finset (Fin v))) Disjoint ∧
      ∀ B ∈ sourceHits D K g \ matchedInside D K U f, Disjoint B U := by
  obtain ⟨V,h,UV,fix,sz,sub,cnt,pair,free⟩ := seeded_placement d e ht (by omega)
    (by nlinarith [Nat.le_mul_self t]) U f j place
  obtain ⟨g,agree,exactly⟩ := critical_completion d e ht V h big (by simpa [sz] using room)
    (by simpa [sz] using slack)
  have actual : sourceHits D K g = matchedInside D K V h := by
    ext B
    simp only [sourceHits,matchedInside,induced,mem_filter]
    constructor
    · rintro ⟨mem,hit⟩
      obtain ⟨inside,inK⟩ := (exactly B mem).mp hit
      exact ⟨⟨mem,inside⟩,inK⟩
    · rintro ⟨⟨mem,inside⟩,inK⟩
      exact ⟨mem,(exactly B mem).mpr ⟨inside,inK⟩⟩
  refine ⟨g,fun x hx => (agree x (UV hx)).trans (fix x hx),?_,actual ▸ sub,actual ▸ pair,actual ▸ free⟩
  rw [← sourceHits_card,actual,cnt]

#print axioms sourceHits
#print axioms sourceHits_card
#print axioms critical_seeded_spectrum
end
end Erdos722.CriticalPrescriptions
