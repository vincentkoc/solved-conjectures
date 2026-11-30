import Green51SparseCollisionAverage
import Green51SparseTargetAverage

/-! # A common graph sample with dense double and no covered target -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical Pointwise
variable {V X Y : Type*} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype X] [Fintype Y]

theorem avoid_dense (e : V ≃ X × Y) (F : Finset (Finset V)) (u b t a : ℕ)
    (sz : ∀ U ∈ F, U.card = u) (room : 3*b^2+t+1 ≤ u) (fit : Fintype.card V*u ≤ a*t)
    (pos : 0 < Fintype.card Y) (four : 4 ≤ Fintype.card X)
    (crowd : 8*F.card*(Fintype.card V*u^b) ≤ Fintype.card Y^b)
    (wedges : 8*F.card*(Fintype.card V*u^2)^b ≤ Fintype.card Y^(b*3))
    (edges : 8*F.card*(3*a)^t ≤ Fintype.card Y^(t*2))
    (ties_budget : 64*Fintype.card V^3 ≤ Fintype.card X^2*Fintype.card Y^4) :
    ∃ f : X → Y, Fintype.card X^2 ≤ 8*(sample e f+sample e f).card ∧
      ∀ U ∈ F, ¬U ⊆ sample e f+sample e f := by
  classical
  let H := Fintype.card Y ^ Fintype.card X
  let C := F.biUnion fun U => crowding e U b
  let W := F.biUnion fun U => packing_hits e (wedge_set (sum_edges univ U)) b
  let M := F.biUnion fun U => packing_hits e (sum_edges univ U) t
  let T := thin_samples e
  have hC : 8*C.card ≤ H := family_fraction F _ (pow_pos pos _)
    (fun U hu => crowded_count e U b (sz U hu).le) crowd
  have hW : 8*W.card ≤ H := family_fraction F _ (pow_pos pos _)
    (fun U hu => wedge_count e U b (sz U hu).le) wedges
  have hM : 8*M.card ≤ H := family_fraction F _ (pow_pos pos _)
    (fun U hu => matching_count e U t a (by simpa only [sz U hu] using fit)) edges
  have hT : 8*T.card ≤ H := by
    apply scaled_fraction (q:=Fintype.card X^2*Fintype.card Y^4) (a:=8*Fintype.card V^3) (by positivity)
    · simpa only [← Nat.mul_assoc] using thin_bound e
    · calc
        _ = 64*Fintype.card V^3 := by ring
        _ ≤ _ := ties_budget
  have Hpos : 0 < H := pow_pos pos _
  have hbad : ((C ∪ W) ∪ (M ∪ T)).card < (univ : Finset (X → Y)).card := by
    have one := card_union_le C W
    have two := card_union_le M T
    have three := card_union_le (C∪W) (M∪T)
    rw [card_univ,Fintype.card_fun]
    change _ < H
    omega
  obtain ⟨f,_,out⟩ := exists_mem_notMem_of_card_lt_card hbad
  have notT : f ∉ T := fun h => out (mem_union_right _ (mem_union_right _ h))
  refine ⟨f,dense_when_outside e four notT,?_⟩
  intro U hu hit
  rcases cover_alternative e U f b t ((sz U hu).symm ▸ room) hit with h|h|h
  · exact out (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨U,hu,h⟩)))
  · exact out (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨U,hu,h⟩)))
  · exact out (mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨U,hu,h⟩)))

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.avoid_dense
