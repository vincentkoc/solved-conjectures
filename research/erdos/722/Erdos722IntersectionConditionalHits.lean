import Erdos722IntersectionSphereCount
import Erdos722OrderedBlockPairOrbit
import Erdos722LocalOverlapMoments

/-! Conditional on one hit, count the second hit by its intersection size with the first block. -/
namespace Erdos722.GlobalOverlap
open Finset Equiv BlockRefinements
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def neighbors (T : Finset (Finset X)) (A : Finset X) (i : ℕ) :=
  T.filter fun B => (B∩A).card=i

theorem pair_hits_uniform (T : Finset (Finset X)) {A B C : Finset X}
    (size : B.card=C.card) (rank : (B∩A).card=(C∩A).card) :
    (blockHit T A∩blockHit T B).card=(blockHit T A∩blockHit T C).card := by
  obtain ⟨u,fix,rot⟩ := pair_over_fixed size rank
  let P := blockHit T A∩blockHit T B
  let Q := blockHit T A∩blockHit T C
  have eq (g : Perm X) : g*u∈P ↔ g∈Q := by
    have comp (S : Finset X) : S.map (g*u).toEmbedding=(S.map u.toEmbedding).map g.toEmbedding := by rw [map_map];rfl
    simp only [P,Q,blockHit,mem_inter,mem_filter,mem_univ,true_and,comp,fix,rot]
  have onto : Q.image (·*u)=P := by
    ext g
    constructor
    · rintro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (eq z).mpr hz
    · intro hg
      have back : g*u⁻¹*u=g := by simp
      exact mem_image.mpr ⟨g*u⁻¹,(eq _).mp (back.symm ▸ hg),back⟩
  change P.card=Q.card
  rw [←onto,card_image_of_injective _ (fun _ _ h => mul_right_cancel h)]

theorem permuted_sphere_hits {k i : ℕ} (T : Finset (Finset X)) (sizes : ∀ B∈T,B.card=k)
    (g : Perm X) (A : Finset X) :
    ((sphere univ A k i).filter fun B => B.map g.toEmbedding∈T).card=(neighbors T (A.map g.toEmbedding) i).card := by
  let S := (sphere univ A k i).filter fun B => B.map g.toEmbedding∈T
  have image : S.image (map g.toEmbedding)=neighbors T (A.map g.toEmbedding) i := by
    ext C
    constructor
    · intro h
      obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      obtain ⟨hs,hit⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hit,by rw [←map_inter,card_map];exact (mem_filter.mp hs).2⟩
    · intro h
      obtain ⟨ht,hr⟩ := mem_filter.mp h
      let B := C.map g.symm.toEmbedding
      have eq : B.map g.toEmbedding=C := by ext x;simp only [B,mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
      have rk : (B∩A).card=i := by rw [←card_map (f:=g.toEmbedding),map_inter,eq];exact hr
      have sk : B.card=k := by simpa only [B,card_map] using sizes C ht
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sk⟩,rk⟩,eq.symm ▸ ht⟩,eq⟩
  exact (card_image_of_injective S (map_injective g.toEmbedding)).symm.trans (congrArg card image)

theorem pair_hit_count {k i : ℕ} (T : Finset (Finset X)) (sizes : ∀ C∈T,C.card=k)
    {A B : Finset X} (sa : A.card=k) (sb : B.card=k) (rank : (B∩A).card=i)
    {n : ℕ} (regular : ∀ C∈T,(neighbors T C i).card=n) :
    (k.choose i*(Fintype.card X-k).choose (k-i))*(blockHit T A∩blockHit T B).card =
      (blockHit T A).card*n := by
  let S := sphere (univ : Finset X) A k i
  let E := blockHit T A
  have ik : i≤k := by rw [←rank,←sb];exact card_le_card inter_subset_left
  have sc : S.card=k.choose i*(Fintype.card X-k).choose (k-i) := by simp only [S,sphere_card (subset_univ A) ik,sa,card_univ]
  have per (C : Finset X) (hc : C∈S) : (E∩blockHit T B).card=(E∩blockHit T C).card := by
    obtain ⟨mem,rk⟩ := mem_filter.mp hc
    exact pair_hits_uniform T (sb.trans (mem_powersetCard.mp mem).2.symm) (rank.trans rk.symm)
  have row (g : Perm X) (hg : g∈E) : loadAt S (blockHit T) g=n := by
    change (S.filter fun C => g∈blockHit T C).card=n
    simp only [blockHit,mem_filter,mem_univ,true_and]
    exact (permuted_sphere_hits T sizes g A).trans (regular _ (mem_filter.mp hg).2)
  have dbl := load_total S (blockHit T) E
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul,Nat.cast_id] at dbl
  calc _ = ∑ _C∈S,(E∩blockHit T B).card := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,sc]
       _ = ∑ C∈S,(E∩blockHit T C).card := sum_congr rfl per
       _ = _ := dbl.symm

#print axioms neighbors
#print axioms pair_hits_uniform
#print axioms permuted_sphere_hits
#print axioms pair_hit_count
end
end Erdos722.GlobalOverlap
