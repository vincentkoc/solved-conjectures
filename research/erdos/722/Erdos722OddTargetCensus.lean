import Erdos722RegularPairTargets
import Erdos722OddEvenSelfMatches

/-! Count distinct disjoint right translates. A nonperiodic block has one image per translation
and at most k² translations can meet the original block. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv RegularPacking HigherRegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def rightImage (A : Finset G) (g : G) := A.map (Equiv.mulRight g).toEmbedding

omit [Fintype G] [DecidableEq G] in
theorem right_image_mul (A : Finset G) (a b : G) : rightImage (rightImage A a) b=rightImage A (a*b) := by
  rw [rightImage,rightImage,map_map,rightImage]
  congr 1
  exact Function.Embedding.ext (fun x => mul_assoc x a b)

theorem meeting_shifts (A : Finset G) :
    (univ.filter (fun a : G => ¬Disjoint A (rightImage A a))).card≤A.card^2 := by
  classical
  have sub : univ.filter (fun a : G => ¬Disjoint A (rightImage A a))⊆
      (A ×ˢ A).image (fun p => p.1⁻¹*p.2) := by
    intro a ha
    obtain ⟨y,hy⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp ha).2
    obtain ⟨inA,img⟩ := mem_inter.mp hy
    obtain ⟨x,hx,eq⟩ := mem_map.mp img
    have rel : x*a=y := eq
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,inA⟩,by simp [←rel]⟩
  exact ((card_le_card sub).trans card_image_le).trans_eq (by rw [card_product,pow_two])

def periodicBlocks (G : Type*) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) :=
  ((univ : Finset G).erase 1).biUnion fun a => fixedBlocks a k

theorem periodic_blocks_bound {k : ℕ} (odd : ¬2∣k) (room : 2*k≤Fintype.card G) :
    (periodicBlocks G k).card≤(Fintype.card G)*(Fintype.card G)^(k/3) := by
  let M := (univ : Finset G).erase 1
  calc
    _≤∑ a∈M,(fixedBlocks a k).card := card_biUnion_le
    _≤∑ _a∈M,(Fintype.card G)^(k/3) := by
      apply sum_le_sum
      intro g h
      exact (self_block_envelope g (mem_erase.mp h).1 room).trans (by rw [selfNumerator,if_neg odd];exact Nat.choose_le_pow ..)
    _≤_ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id];exact Nat.mul_le_mul_right _ (card_le_univ _)

theorem free_right_images {k : ℕ} {A : Finset G} (size : A.card=k) (free : A∉periodicBlocks G k) :
    Function.Injective (rightImage A) := by
  intro a b eq
  by_contra ne
  have nz : a*b⁻¹≠1 := fun h => ne (mul_inv_eq_one.mp h)
  have rel := congrArg (fun S => rightImage S b⁻¹) eq
  rw [right_image_mul,right_image_mul,mul_inv_cancel] at rel
  have iden : rightImage A (1 : G)=A := by
    unfold rightImage
    rw [show (Equiv.mulRight (1:G)).toEmbedding=Function.Embedding.refl G from Function.Embedding.ext (fun x => mul_one x)]
    exact map_refl
  apply free (mem_biUnion.mpr ⟨a*b⁻¹,mem_erase.mpr ⟨nz,mem_univ _⟩,?_⟩)
  simp only [fixedBlocks,mem_filter]
  exact ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,rel.trans iden⟩

def disjointImages (A : Finset G) := (univ.filter (fun a : G => Disjoint A (rightImage A a))).image (rightImage A)

theorem disjoint_image_size (A : Finset G) : (disjointImages A).card≤Fintype.card G :=
  card_image_le.trans (card_le_univ _)

theorem free_disjoint_deficit {k : ℕ} {A : Finset G} (size : A.card=k) (free : A∉periodicBlocks G k) :
    Fintype.card G≤(disjointImages A).card+k^2 := by
  have part := card_filter_add_card_filter_not (s:=univ) (p:=fun a : G => Disjoint A (rightImage A a))
  have lim := meeting_shifts A
  rw [card_univ] at part
  rw [disjointImages,card_image_of_injective _ (free_right_images size free),←size]
  omega

theorem target_row_count (k : ℕ) :
    (regularPairTargets G k).card=∑ A∈(univ : Finset G).powersetCard k,(disjointImages A).card := by
  let K := (univ : Finset G).powersetCard k
  let T := regularPairTargets G k
  have maps : ∀ z∈T,z.1∈K := fun z h =>
    mem_powersetCard.mpr ⟨subset_univ _,(mem_ambientPairs.mp (mem_filter.mp h).1).1⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro A hA
  have sz := (mem_powersetCard.mp hA).2
  apply card_nbij' Prod.snd (fun B => (A,B))
  · intro z hz
    obtain ⟨ht,eq⟩ := mem_filter.mp hz
    obtain ⟨ha,a,img⟩ := mem_filter.mp ht
    have dis := (mem_ambientPairs.mp ha).2.2
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [←eq]
      change Disjoint z.1 (z.1.map _)
      rwa [img]
    · rw [←eq]
      exact img
  · intro B hb
    obtain ⟨a,h,rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ambientPairs.mpr ⟨sz,by simp [rightImage,sz],(mem_filter.mp h).2⟩,a,rfl⟩,rfl⟩
  · intro z h
    exact Prod.ext (mem_filter.mp h).2.symm rfl
  · intro _ _
    rfl

theorem regular_target_census {k : ℕ} (odd : ¬2∣k) (room : 2*k≤Fintype.card G) :
    let v := Fintype.card G
    let K := v.choose k
    let T := (regularPairTargets G k).card
    T≤K*v ∧ K*v≤T+(K*k^2+v^2*v^(k/3)) := by
  let v := Fintype.card G
  let K := (univ : Finset G).powersetCard k
  let B := periodicBlocks G k
  have kc : K.card=v.choose k := by simp [K,v]
  have each (A : Finset G) (h : A∈K) :
      v≤(disjointImages A).card+(k^2+if A∈B then v else 0) := by
    by_cases bad : A∈B
    · rw [if_pos bad];omega
    · rw [if_neg bad,Nat.add_zero];exact free_disjoint_deficit (mem_powersetCard.mp h).2 bad
  have small : (∑ A∈K,if A∈B then v else 0)≤v*(v^(k/3))*v := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right _ ((card_le_card (t:=B) (fun _ h => (mem_filter.mp h).2)).trans
      (periodic_blocks_bound odd room))
  change (regularPairTargets G k).card≤v.choose k*v ∧ v.choose k*v≤(regularPairTargets G k).card+_
  rw [target_row_count,←kc]
  constructor
  · exact (sum_le_sum (s:=K) (fun A _ => disjoint_image_size A)).trans_eq (by simp [v])
  · have bound := sum_le_sum each
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib] at bound
    change K.card*v≤(∑ A∈K,(disjointImages A).card)+(K.card*k^2+v^2*v^(k/3))
    exact bound.trans (Nat.add_le_add_left (Nat.add_le_add_left (small.trans_eq (by ring)) _) _)

#print axioms rightImage
#print axioms right_image_mul
#print axioms meeting_shifts
#print axioms periodicBlocks
#print axioms periodic_blocks_bound
#print axioms free_right_images
#print axioms disjointImages
#print axioms disjoint_image_size
#print axioms free_disjoint_deficit
#print axioms target_row_count
#print axioms regular_target_census
end
end Erdos722.OddRegularPoisson
