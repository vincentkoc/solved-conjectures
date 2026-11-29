import Erdos722AffineTripleCover
import Erdos722FillingEditGauges

/-! # Exact transversal edit distance from a maximal point group to rigidity -/
namespace Erdos722.RigidityDistance
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

/-- Every edit contributes at most three four-valued measurements. -/
theorem edits_required (hd : 3≤d) {a b : AllFillings d}
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1))
    (rigid : Nat.card (automorphisms (design d hd b))=1) :
    tripleCount d≤(changed a b).card := by
  have bound := group_order_edit_bound hd a b
  rw [maximal,rigid,mul_one,show 64=4^3 by decide,←pow_mul] at bound
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1<4)).mp bound
  unfold tripleCount
  omega

theorem cover_kills (hd : 3≤d) {t : Cube d → Fibre} (ht : t∈motionGroup hd (replace (cover hd))) :
    t=0 := by
  obtain ⟨o,clear⟩ := clear_point hd
  obtain ⟨affine,off⟩ := (replacement_motions _ o clear t).mp ht
  apply offset_zero_on_basis affine
  intro x hx
  obtain ⟨i,rfl⟩ := marks_cover x hx
  obtain ⟨B,hB,mem⟩ := cover_mark hd i
  exact off B hB _ mem

theorem rigid_cover (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    Nat.card (automorphisms (design d hd (replaceCosets g u (cover hd))))=1 := by
  let G := motionGroup hd (replaceCosets g u (cover hd))
  have zero (t : G) : t=0 := by
    have z := cover_kills hd ((coset_replacement_motion g u _ t.val).mp t.prop)
    apply Subtype.ext
    funext x
    apply (g x).symm.injective
    exact (congrFun z x).trans (map_zero (g x).symm).symm
  rw [←motion_group_order]
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => (zero x).trans (zero y).symm⟩,⟨0⟩⟩

/-- All maximal fillings of the fixed-path construction have the same exact
distance, even when the competitor may use an arbitrary Latin cube on each edited block. -/
theorem nearest_rigid (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) :
    IsLeast {k : ℕ | ∃ b : AllFillings d, (changed a b).card=k ∧
      Nat.card (automorphisms (design d hd b))=1} (tripleCount d) := by
  obtain ⟨g,_,law⟩ := maximal_group_gauge hd a maximal
  obtain ⟨u,rfl⟩ := filling_from_gauge (pathArray d hd) a g fun t => (law t).mpr
  let b := replaceCosets g u (cover hd)
  have rigid := rigid_cover hd g u
  have upper := (card_le_card (coset_changed_subset g u (cover hd))).trans (cover_card hd)
  refine ⟨⟨b,le_antisymm upper (edits_required hd maximal rigid),rigid⟩,?_⟩
  rintro k ⟨b,rfl,h⟩
  exact edits_required hd maximal h

/-- The carrier and both block-design predicates are the host's original ones.
The full point group quantifies over every permutation of the labelled carrier. -/
theorem sharp_design_pair (d : ℕ) (hd : 3≤d) :
    ∃ a b : AllFillings d, (changed a b).card=(d+3)/3 ∧
      (design d hd a).IsBlockDesign 3 4 ∧ (design d hd b).IsBlockDesign 3 4 ∧
      (binaryIncidence (design d hd b)).rank+(d+1)=4*2^d ∧
      Nat.card (automorphisms (design d hd a))=4^(d+1) ∧
      (∀ e : automorphisms (design d hd b), e=1) := by
  obtain ⟨b,ed,rigid⟩ := (nearest_rigid hd (plain d) (plain_order hd)).1
  exact ⟨plain d,b,ed,(design_rank d hd _).1,(design_rank d hd _).1,(design_rank d hd _).2,
    plain_order hd,fun e => (Nat.card_eq_one_iff_unique.mp rigid).1.elim e 1⟩

#print axioms edits_required
#print axioms rigid_cover
#print axioms nearest_rigid
#print axioms sharp_design_pair
end
end Erdos722.RigidityDistance
