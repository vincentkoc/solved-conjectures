import Green51JointMissingSums
import Green51UniformBalancedColourings

/-! # The distinct colour and direction pairs omitted by a labelled partition -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V] {L : ℕ}

def pair_space (V : Type*) [Zero V] [DecidableEq V] [Fintype V] (L : ℕ) : Finset (Fin L × V) :=
  univ ×ˢ (univ.erase 0)

noncomputable def missing_pairs (w : V → Fin L) : Finset (Fin L × V) :=
  (pair_space V L).filter fun p => p.2 ∉ word_cell w p.1+word_cell w p.1

def directions (J : Finset (Fin L × V)) (i : Fin L) : Finset V :=
  univ.filter fun z => (i,z)∈J

@[simp] theorem mem_directions (J : Finset (Fin L × V)) (i : Fin L) (z : V) :
    z∈directions J i ↔ (i,z)∈J := by simp [directions]

theorem direction_card (J : Finset (Fin L × V)) (i : Fin L) :
    (directions J i).card=(J.filter (fun u => u.1=i)).card := by
  let e : V ↪ Fin L × V := ⟨Prod.mk i,fun _ _ h => congrArg Prod.snd h⟩
  have eq' : (directions J i).map e=J.filter (fun u => u.1=i) := by
    ext ⟨j,z⟩
    simp only [mem_map,mem_filter,mem_directions]
    constructor
    · rintro ⟨y,hy,h⟩
      change (i,y)=(j,z) at h
      cases h
      exact ⟨hy,rfl⟩
    · rintro ⟨hz,rfl⟩
      exact ⟨z,hz,rfl⟩
  rw [←eq',card_map]

theorem direction_mass (J : Finset (Fin L × V)) :
    ∑ i∈J.image Prod.fst,(directions J i).card=J.card := by
  simp_rw [direction_card]
  exact (card_eq_sum_card_fiberwise (s:=J) (t:=J.image Prod.fst) (f:=Prod.fst)
    (fun p hp => mem_image_of_mem _ hp)).symm

theorem all_missing (J : Finset (Fin L × V)) (valid : J⊆pair_space V L) (w : V → Fin L) :
    (∀ i∈J.image Prod.fst, Disjoint (word_cell w i+word_cell w i) (directions J i)) ↔ J⊆missing_pairs w := by
  constructor
  · intro h p hp
    exact mem_filter.mpr ⟨valid hp,fun inSum =>
      disjoint_left.mp (h p.1 (mem_image_of_mem _ hp)) inSum ((mem_directions ..).mpr hp)⟩
  · intro h i _hi
    apply disjoint_left.mpr
    intro z inz hz
    exact (mem_filter.mp (h ((mem_directions ..).mp hz))).2 inz

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.pair_space
#print axioms Green51BalancedOmissions.missing_pairs
#print axioms Green51BalancedOmissions.directions
#print axioms Green51BalancedOmissions.mem_directions
#print axioms Green51BalancedOmissions.direction_card
#print axioms Green51BalancedOmissions.direction_mass
#print axioms Green51BalancedOmissions.all_missing
