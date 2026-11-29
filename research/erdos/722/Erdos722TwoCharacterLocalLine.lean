import Erdos722PeriodKernelDescent

/-! # Proper local constraints on a binary two-character quotient -/
namespace Erdos722.IndexFourMotions
open FourPoint IndexTwoMotions

/-- A nonzero direction in a binary plane determines its unique annihilating line. -/
theorem perpendicular_line : ∀ w : Fibre,w≠0 → ∃ c : Fibre,c≠0 ∧
    ∀ y : Fibre,dot c y=0 ↔ y=0 ∨ y=w := by decide +kernel

/-- A proper subgroup of the four-element plane containing w contains only zero and w. -/
theorem plane_line (S : AddSubgroup Fibre) {w z : Fibre} (hn : w≠0) (inside : w∈S)
    (outside : z∉S) (y : Fibre) : y∈S ↔ y=0 ∨ y=w := by
  refine ⟨fun hy => ?_,?_⟩
  · by_contra! h
    have span : ∀ w y z : Fibre,w≠0 → y≠0 → y≠w → z=0 ∨ z=w ∨ z=y ∨ z=w+y := by decide +kernel
    rcases span w y z hn h.1 h.2 with rfl|rfl|rfl|rfl
    · exact outside S.zero_mem
    · exact outside inside
    · exact outside hy
    · exact outside (S.add_mem inside hy)
  · rintro (rfl|rfl)
    · exact S.zero_mem
    · exact inside

/-- A proper local condition containing the global kernel is a single character
when at least one nonzero quotient direction is invisible to this restriction. -/
theorem local_line {X : Type*} [AddCommGroup X] (L : X →+ Fibre) (R : X →+ Word)
    (q : LatinFillings.Quasigroup) (inside : L.ker≤(periods q).comap R)
    {v w : X} (bad : ¬Period q (R v)) (blind : R w=0) (active : L w≠0) :
    ∃ c : Fibre,c≠0 ∧ ∀ x,Period q (R x) ↔ dot c (L x)=0 := by
  let T := (periods q).comap R
  let S := T.map L
  have pull (x : X) : L x∈S ↔ x∈T := by
    constructor
    · rintro ⟨u,hu,eq⟩
      have h : x-u∈L.ker := by change L (x-u)=0;rw [map_sub,eq,sub_self]
      have sum := T.add_mem (inside h) hu
      simpa only [sub_add_cancel] using sum
    · exact fun h => ⟨x,h,rfl⟩
  have pos : L w∈S := (pull w).mpr (by change R w∈periods q;rw [blind];exact (periods q).zero_mem)
  have neg : L v∉S := fun h => bad ((pull v).mp h)
  obtain ⟨c,nz,kernel⟩ := perpendicular_line (L w) active
  exact ⟨c,nz,fun x => (pull x).symm.trans ((plane_line S active pos neg (L x)).trans (kernel _).symm)⟩

#print axioms perpendicular_line
#print axioms plane_line
#print axioms local_line
end Erdos722.IndexFourMotions
