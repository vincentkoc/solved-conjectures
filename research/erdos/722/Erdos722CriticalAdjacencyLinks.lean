import Erdos722CriticalPairCensus
import Erdos722BoundedOrbitSignatures
import Erdos722RegularAdjacencyCounts
import Erdos722PermutationUnionTargets

/-! Pointed intersection counts. A positive overlap contains an adjacent pair.
If a prescribed point belongs to this pair, only two possible edges contribute. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv GlobalOverlap HigherRegularPacking CriticalDirections
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def supersets (k : ℕ) (U : Finset X) := (ksets k).filter (fun A => U⊆A)

theorem supersets_count {k : ℕ} (U : Finset X) (uk : U.card≤k) :
    (supersets k U).card=(Fintype.card X-U.card).choose (k-U.card) := by
  have eq : supersets k U=sphere univ U k U.card := by
    ext A
    simp only [supersets,ksets,sphere,mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h;rw [inter_eq_right.mpr h]
    · intro h
      exact (eq_of_subset_of_card_le inter_subset_right h.ge).symm ▸ inter_subset_left
  rw [eq,sphere_card (subset_univ _) uk,Nat.choose_self,one_mul,card_univ]

def seedsAt (s : Perm X) (k t : ℕ) (x : X) := (overlapClass s k t).filter (fun U => x∈U)

theorem seeds_single (s : Perm X) {k t : ℕ} (hk : 1≤k) (x : X) :
    (seedsAt s k t x).card≤(Fintype.card X-1).choose (k-1) := by
  have c := supersets_count ({x} : Finset X) (by simpa only [card_singleton] using hk)
  rw [card_singleton] at c
  rw [←c]
  apply card_le_card
  intro U hu
  obtain ⟨inside,hx⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨(mem_filter.mp inside).1,singleton_subset_iff.mpr hx⟩

theorem adjacent_seed_point {k t : ℕ} (hk : 3≤k) (ht : 0<t) (s : Perm X)
    (free : ∀ x,s x≠x) (x : X) :
    (seedsAt s k t x).card≤3*(Fintype.card X)^(k-2) := by
  let v := Fintype.card X
  let A := supersets k ({x,s x} : Finset X)
  let B := supersets k ({s.symm x,x} : Finset X)
  let F := fun y : X => if x=y ∨ x=s y then ∅ else supersets k ({x,y,s y} : Finset X)
  have bounded (U : Finset X) (d : ℕ) (sz : U.card=d) (dk : d≤k) :
      (supersets k U).card≤v^(k-d) := by
    rw [supersets_count U (sz.trans_le dk),sz]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have one : A.card≤v^(k-2) := bounded _ 2 (by simp [(free x).symm]) (by omega)
  have sx : s.symm x≠x := by
    intro h
    exact free x (by simpa using (congrArg s h).symm)
  have two : B.card≤v^(k-2) := bounded _ 2 (by simp [sx]) (by omega)
  have three (y : X) : (F y).card≤v^(k-3) := by
    by_cases h : x=y ∨ x=s y
    · simp [F,h]
    · simp only [F,if_neg h]
      exact bounded _ 3 (by simp [not_or.mp h,(free y).symm]) hk
  have cover : seedsAt s k t x ⊆ (A∪B) ∪ univ.biUnion F := by
    intro U hu
    obtain ⟨hc,hx⟩ := mem_filter.mp hu
    obtain ⟨ku,meet⟩ := mem_filter.mp hc
    obtain ⟨a,ha⟩ := card_pos.mp (meet ▸ ht)
    obtain ⟨im,ha⟩ := mem_inter.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp im
    change s y∈U at ha
    by_cases yx : x=y
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ku,insert_subset hx (singleton_subset_iff.mpr ha)⟩))
    by_cases sy : x=s y
    · have inback : s.symm x∈U := by simpa [sy] using hy
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ku,insert_subset inback (singleton_subset_iff.mpr hx)⟩))
    · apply mem_union_right _ (mem_biUnion.mpr ⟨y,mem_univ _,?_⟩)
      simp only [F,if_neg (not_or.mpr ⟨yx,sy⟩)]
      exact mem_filter.mpr ⟨ku,insert_subset hx (insert_subset hy (singleton_subset_iff.mpr ha))⟩
  have side : (univ.biUnion F).card≤v*v^(k-3) :=
    by simpa only [card_univ,v] using list_card (univ : Finset X) F _ (fun y _ => three y)
  have eq : v*v^(k-3)=v^(k-2) := by rw [←pow_succ',show k-3+1=k-2 by omega]
  exact (card_le_card cover).trans ((card_union_le ..).trans
    ((Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add one two)) (side.trans_eq eq)).trans_eq (by ring)))

def shifted (s : Perm X) (U : Finset X) : Mark X := (U,U.map s.toEmbedding)

def targetPairs (s : Perm X) (k t : ℕ) := (overlapClass s k t).image (shifted s)

theorem target_count (s : Perm X) (k t : ℕ) : (targetPairs s k t).card≤(overlapClass s k t).card :=
  card_image_le

theorem target_point (s : Perm X) (k t : ℕ) (x : X) :
    (through (targetPairs s k t) x).card≤(seedsAt s k t x).card+(seedsAt s k t (s.symm x)).card := by
  let W := seedsAt s k t x ∪ seedsAt s k t (s.symm x)
  have cover : through (targetPairs s k t) x ⊆ W.image (shifted s) := by
    intro p hp
    obtain ⟨q,hx⟩ := mem_filter.mp hp
    obtain ⟨U,hu,rfl⟩ := mem_image.mp q
    apply mem_image_of_mem
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)
    · obtain ⟨y,hy,eq⟩ := mem_map.mp h
      exact mem_union_right _ (mem_filter.mpr ⟨hu,by simpa [←eq] using hy⟩)
  exact (card_le_card cover).trans (card_image_le.trans (card_union_le ..))

#print axioms supersets_count
#print axioms seeds_single
#print axioms adjacent_seed_point
#print axioms target_point
end
end Erdos722.CriticalOrbitPacking
