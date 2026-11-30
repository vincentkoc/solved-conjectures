import Green51DistinctSumMatchings
import Green51SparseTargetAverage

/-! # Upper tails for a fully covered affine target -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51TypicalGraphDoubles
open scoped Classical Pointwise
variable {V X Y : Type*} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype X] [Fintype Y]

noncomputable def covered (e : V ≃ X × Y) (F : Finset (Finset V)) : Finset (X → Y) :=
  univ.filter fun f => ∃ U ∈ F, U ⊆ sample e f+sample e f

theorem family_tail (e : V ≃ X × Y) (F : Finset (Finset V)) (u b t B R : ℕ)
    (sz : ∀ U ∈ F, U.card=u) (room : 3*b^2+t+1 ≤ u) (half : Fintype.card V/2 ≤ B)
    (pos : 0 < Fintype.card Y) (crowd : 8*R*F.card*(Fintype.card V*u^b) ≤ Fintype.card Y^b)
    (wedges : 8*R*F.card*(Fintype.card V*u^2)^b ≤ Fintype.card Y^(b*3))
    (colors : 8*R*F.card*(u.choose t*B^t) ≤ Fintype.card Y^(t*2)) :
    R*(covered e F).card ≤ Fintype.card Y^Fintype.card X := by
  classical
  let H := Fintype.card Y^Fintype.card X
  let g := fun w : Finset V => ∑ x ∈ w, x
  let C := F.biUnion fun U => crowding e U b
  let W := F.biUnion fun U => packing_hits e (wedge_set (sum_edges univ U)) b
  let M := F.biUnion fun U => rainbow_hits e (sum_edges univ U) g U t
  have hC : (8*R)*C.card ≤ H := family_fraction F _ (pow_pos pos _)
    (fun U hu => crowded_count e U b (sz U hu).le) crowd
  have hW : (8*R)*W.card ≤ H := family_fraction F _ (pow_pos pos _)
    (fun U hu => wedge_count e U b (sz U hu).le) wedges
  have hM : (8*R)*M.card ≤ H := by
    apply family_fraction F _ (pow_pos pos (t*2)) _ colors
    intro U hu
    have here := rainbow_bound e (sum_edges univ U) g U t B (fun w hw => (edge_shape hw).2.1)
      (fun z _ => (half_edge_budget univ U z).trans half)
    simpa only [sz U hu] using here
  have sub : covered e F ⊆ C ∪ (W ∪ M) := by
    intro f hf
    obtain ⟨U,hu,hit⟩ := (mem_filter.mp hf).2
    rcases labeled_alternative e U f b t ((sz U hu).symm ▸ room) hit with h|h|h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨U,hu,h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨U,hu,h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨U,hu,h⟩))
  have h := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  have le := Nat.mul_le_mul_left R h
  simp only [Nat.mul_add] at le
  simp only [Nat.mul_assoc] at hC hW hM
  omega

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.covered
#print axioms Green51TypicalGraphDoubles.family_tail
