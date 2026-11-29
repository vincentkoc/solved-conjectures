import Erdos722PointExtensionRanks

/-! A prescribed point map on a sparse pair of Steiner designs has few extensions with extra common blocks. -/
namespace Erdos722.PrescribedPacking
open Finset Equiv GlobalOverlap
noncomputable section

def badExtensions {v : ℕ} (U : Finset (Fin v)) (f : Perm (Fin v)) (D K : Finset (Finset (Fin v))) :=
  (extensions U f).filter fun g => ∃ B∈D, ¬B⊆U ∧ B.map g.toEmbedding∈K

private theorem cover {v : ℕ} (t : ℕ) (U : Finset (Fin v)) (f : Perm (Fin v))
    (D K : Finset (Finset (Fin v))) :
    (badExtensions U f D K).card ≤
      (∑ a∈range t, ∑ B∈neighbors D U a,hits U B f K)+
      ∑ B∈D.filter (fun B => t≤(B∩U).card ∧ ¬B⊆U),hits U B f K := by
  classical
  let H := D.filter (fun B => t≤(B∩U).card ∧ ¬B⊆U)
  let E (B : Finset (Fin v)) := (extensions U f).filter fun g => B.map g.toEmbedding∈K
  let L (a : ℕ) := (neighbors D U a).biUnion E
  have sub : badExtensions U f D K⊆(range t).biUnion L ∪ H.biUnion E := by
    intro g hg
    obtain ⟨gg,B,hB,out,hit⟩ := mem_filter.mp hg
    have hE : g∈E B := mem_filter.mpr ⟨gg,hit⟩
    by_cases small : (B∩U).card<t
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_range.mpr small,mem_biUnion.mpr
        ⟨B,mem_filter.mpr ⟨hB,rfl⟩,hE⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,by omega,out⟩,hE⟩)
  apply (card_le_card sub).trans (card_union_le .. |>.trans ?_)
  apply Nat.add_le_add _ (card_biUnion_le ..)
  exact (card_biUnion_le ..).trans (sum_le_sum fun a _ => (show (L a).card≤∑ B∈neighbors D U a,hits U B f K from card_biUnion_le))

theorem bad_extension_bound {v t k : ℕ} {D K : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (target : K.IsBlockDesign t k)
    (U : Finset (Fin v)) (f : Perm (Fin v)) (room : 2*U.card≤v) (large : 4*k≤v) (gap : 2*t<k) :
    v*(badExtensions U f D K).card ≤
      packingFactor k*(t+U.card.choose t)*(extensions U f).card := by
  classical
  let H := D.filter (fun B => t≤(B∩U).card ∧ ¬B⊆U)
  let C := packingFactor k*(extensions U f).card
  have nH : H.card≤U.card.choose t := (card_le_card (show H ⊆ D.filter (fun B => t≤(B∩U).card) from
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)).trans (many_fixed_points design U)
  have low : ∀ a∈range t,v*(∑ B∈neighbors D U a,hits U B f K)≤C :=
    fun _ ha => low_rank_hits design target U f room large gap (mem_range.mp ha)
  have high : ∀ B∈H,v*hits U B f K≤C := by
    intro B hB
    obtain ⟨mem,hi,out⟩ := mem_filter.mp hB
    exact high_hits target U B f room large (design.1 B mem) hi out
  have all := Nat.mul_le_mul_left v (cover t U f D K)
  rw [Nat.mul_add,mul_sum,mul_sum] at all
  apply all.trans
  have bound := Nat.add_le_add (sum_le_sum low) (sum_le_sum high)
  simp only [sum_const,nsmul_eq_mul,card_range] at bound
  exact bound.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right C nH) _).trans_eq (by dsimp [C];ring))

theorem extend_prescribed_points {v t k : ℕ} {D K : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (target : K.IsBlockDesign t k)
    (U : Finset (Fin v)) (f : Perm (Fin v)) (room : 2*U.card≤v) (large : 4*k≤v) (gap : 2*t<k)
    (slack : packingFactor k*(t+U.card.choose t)<v) :
    ∃ g : Perm (Fin v), (∀ x∈U,g x=f x) ∧
      ∀ B∈D,(B.map g.toEmbedding∈K ↔ B⊆U ∧ B.map f.toEmbedding∈K) := by
  classical
  have pos := card_pos.mpr ⟨f,extension_self U f⟩
  have fewer := (bad_extension_bound design target U f room large gap).trans_lt
    (Nat.mul_lt_mul_of_pos_right slack pos)
  obtain ⟨g,gg,good⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_left fewer)
  have same := mem_extensions.mp gg
  refine ⟨g,same,?_⟩
  intro B mem
  have eq (inside : B⊆U) : B.map g.toEmbedding=B.map f.toEmbedding := by
    rw [map_eq_image,map_eq_image]
    exact image_congr (fun x hx => same x (inside hx))
  constructor
  · intro hit
    have inside : B⊆U := by
      by_contra h
      exact good (mem_filter.mpr ⟨gg,B,mem,h,hit⟩)
    exact ⟨inside,eq inside ▸ hit⟩
  · rintro ⟨inside,hit⟩
    rwa [eq inside]

#print axioms badExtensions
#print axioms bad_extension_bound
#print axioms extend_prescribed_points
end
end Erdos722.PrescribedPacking
