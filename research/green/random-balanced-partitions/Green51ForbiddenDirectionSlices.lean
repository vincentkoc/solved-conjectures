import Mathlib

/-! # Extending a fixed-size set while excluding prescribed sum directions -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise
namespace Green51PartitionFailure
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

def avoiding (A T : Finset V) (j : ℕ) : Finset (Finset V) :=
  (A.powersetCard j).filter fun C => Disjoint (C+C) T

def safe_points (A C T : Finset V) := A\(C∪(T+C))

theorem safe_card (A C T : Finset V) :
    A.card-(T.card+1)*C.card ≤ (safe_points A C T).card := by
  have h := card_union_le (s:=C) (t:=T+C)
  have h' : (T+C).card ≤ T.card*C.card := card_add_le
  have eq' := card_sdiff_add_card_inter A (C∪(T+C))
  have cap := card_le_card (inter_subset_right (s₁:=A) (s₂:=C∪(T+C)))
  unfold safe_points
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem insert_avoids {A T C : Finset V} {j : ℕ} (nz : 0∉T)
    (ok : C∈avoiding A T j) {x : V} (hx : x∈safe_points A C T) :
    insert x C∈avoiding A T (j+1) := by
  obtain ⟨s,old⟩ := mem_filter.mp ok
  obtain ⟨inc,size⟩ := mem_powersetCard.mp s
  obtain ⟨inside,fresh⟩ := mem_sdiff.mp hx
  have nt : x∉C := fun h => fresh (mem_union_left _ h)
  have forb (c : V) (hc : c∈C) : x+c∉T := fun ht => fresh (mem_union_right _ (mem_add.mpr
    ⟨x+c,ht,c,hc,by rw [add_assoc,ZModModule.add_self,add_zero]⟩))
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset inside inc,by simp [nt,size]⟩,?_⟩
  apply Finset.disjoint_left.mpr
  intro z hz hit
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  rcases mem_insert.mp ha with ax|ac
  · subst a
    rcases mem_insert.mp hb with bx|bc
    · subst b
      rw [ZModModule.add_self x] at hit
      exact nz hit
    · exact forb b bc hit
  · rcases mem_insert.mp hb with bx|bc
    · subst b
      rw [add_comm a x] at hit
      exact forb a ac hit
    · exact Finset.disjoint_left.mp old (mem_add.mpr ⟨a,ac,b,bc,rfl⟩) hit

end Green51PartitionFailure

#print axioms Green51PartitionFailure.avoiding
#print axioms Green51PartitionFailure.safe_points
#print axioms Green51PartitionFailure.safe_card
#print axioms Green51PartitionFailure.insert_avoids
