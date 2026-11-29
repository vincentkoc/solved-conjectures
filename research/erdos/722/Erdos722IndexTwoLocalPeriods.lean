import Erdos722AffinePeriodCharacters

/-! # Index-two common periods of a Latin cube on a four-point binary fibre -/
namespace Erdos722.IndexTwoMotions
open FourPoint LatinFillings PathTransport
open scoped Classical
noncomputable section

abbrev Word := Fin 3 → Fibre

def value (q : Quasigroup) (x : Word) : Fibre :=
  symbols.symm (q.val (symbols (x 0)) (symbols (x 1)) (symbols (x 2)))

def total (x : Word) := x 0+x 1+x 2

def defect (q : Quasigroup) (x : Word) := value q x+total x

def Period (q : Quasigroup) (u : Word) := ∀ x,defect q (x+u)=defect q x

theorem total_single (j : Fin 3) (w : Fibre) : total (Pi.single j w)=w := by
  fin_cases j <;> simp [total,Pi.single,Function.update]

theorem latin_single (q : Quasigroup) (j : Fin 3) {w : Fibre} (nz : w≠0) :
    value q (Pi.single j w)≠value q 0 := by
  intro eq
  have h := congrArg symbols eq
  apply nz
  apply symbols.injective
  fin_cases j
  · exact (q.prop.1 _ _) (by simpa [value,Pi.single,Function.update] using h)
  · exact (q.prop.2.1 _ _) (by simpa [value,Pi.single,Function.update] using h)
  · exact (q.prop.2.2 _ _) (by simpa [value,Pi.single,Function.update] using h)

theorem defect_eq {q : Quasigroup} {χ : Word →+ ZMod 2} (cut : ∀ u,Period q u ↔ χ u=0)
    {x y : Word} (eq : χ x=χ y) : defect q x=defect q y := by
  have h := (cut (x-y)).mpr (by simp [eq])
  simpa only [show y+(x-y)=x by abel] using h y

private theorem bit_cases (c : ZMod 2) : c=0 ∨ c=1 :=
  (by decide +kernel : ∀ z : ZMod 2,z=0 ∨ z=1) c

/-- A codimension-one period constraint must annihilate the same nonzero fibre direction
on every input axis. Its binary character therefore has tensor rank one. -/
theorem common_line {q : Quasigroup} {χ : Word →+ ZMod 2} (active : ∃ u,χ u≠0)
    (cut : ∀ u,Period q u ↔ χ u=0) : ∃ w : Fibre,w≠0 ∧ ∀ j : Fin 3,χ (Pi.single j w)=0 := by
  obtain ⟨u,nonzero⟩ := active
  have on := (bit_cases (χ u)).resolve_left nonzero
  let w := defect q u-defect q 0
  have diff : defect q u≠defect q 0 := by
    intro same
    have flat (x : Word) : defect q x=defect q 0 := by
      rcases bit_cases (χ x) with off | one
      · exact defect_eq cut (off.trans (map_zero χ).symm)
      · exact (defect_eq cut (one.trans on.symm)).trans same
    exact nonzero ((cut u).mp (fun x => (flat _).trans (flat x).symm))
  have nz : w≠0 := sub_ne_zero.mpr diff
  refine ⟨w,nz,fun j => ?_⟩
  by_contra notzero
  have hit := defect_eq cut (((bit_cases _).resolve_left notzero).trans on.symm)
  have eq : value q (Pi.single j w)+w=defect q u := by simpa only [defect,total_single] using hit
  have orig : defect q u=value q 0+w := by
    change defect q u=value q 0+(defect q u-defect q 0)
    rw [show defect q 0=value q 0 by simp [defect,total]]
    abel
  exact latin_single q j nz (add_right_cancel (eq.trans orig))

#print axioms latin_single
#print axioms common_line
end
end Erdos722.IndexTwoMotions
