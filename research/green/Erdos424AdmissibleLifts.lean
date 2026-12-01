import Erdos424AffineResidueMaps

/-! Uniformize the finitely many affine paths and descend from the modulus
six times the prescribed one. -/

namespace Erdos424AdmissibleLifts

open Erdos424 Erdos424AffineResidueMaps

def admissible (M y : ℕ) : Prop := ¬ 3 ∣ M ∨ y % 3 ≠ 1

def fibre (M y : ℕ) : Set ℕ := {x | x ∈ generatedSet ∧ x % M = y % M}

theorem compatible (M y : ℕ) (h : admissible M y) :
    ∃ z : ℕ, z % M = y % M ∧ z % 3 ≠ 1 := by
  by_cases hy : y%3 = 1
  · have hm : ¬ 3 ∣ M := h.resolve_right (not_not_intro hy)
    refine ⟨y+M,by simp,?_⟩
    rw [Nat.add_mod,hy]
    omega
  · exact ⟨y,rfl,hy⟩

theorem inadmissible {M y : ℕ} (h : ¬ admissible M y) : fibre M y = ∅ := by
  change ¬ (¬ 3 ∣ M ∨ y%3 ≠ 1) at h
  push_neg at h
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨hn,he⟩
  have hmod := congrArg (· % 3) he
  rw [Nat.mod_mod_of_dvd _ h.1,Nat.mod_mod_of_dvd _ h.1,h.2] at hmod
  exact (Erdos424CongruenceObstruction.generated hn).2 hmod

theorem path_for_residue (M y : ℕ) (hM : 0 < M) (hy : admissible M y) (r : Fin (6*M)) :
    ∃ a d N : ℕ, 0 < a ∧ ∀ x ≥ N, x ∈ generatedSet → x % (6*M) = r.val →
      d < a*x ∧ a*x-d ∈ fibre M y := by
  have d3 : 3 ∣ 6*M := ⟨2*M,by ring⟩
  have dm : M ∣ 6*M := dvd_mul_left M 6
  obtain ⟨z,hz,hz3⟩ := compatible M y hy
  by_cases hr : r.val%3 = 1
  · refine ⟨1,0,1,by decide,?_⟩
    intro x _ hx he
    have eq := congrArg (· % 3) he
    rw [Nat.mod_mod_of_dvd _ d3,hr] at eq
    exact ((Erdos424CongruenceObstruction.generated hx).2 eq).elim
  obtain ⟨a,d,N,ha,he,hw⟩ := all_classes M hM hr hz3
  refine ⟨a,d,N,ha,?_⟩
  intro x hN hx hxmod
  obtain ⟨hd,hg⟩ := hw x hN hx
  have xr : (x : ZMod (6*M)) = (r.val : ZMod (6*M)) := by
    rw [← ZMod.natCast_mod x (6*M),hxmod]
  have result : ((a*x-d : ℕ) : ZMod (6*M)) = (z : ZMod (6*M)) := by
    rw [Nat.cast_sub hd.le,Nat.cast_mul,xr]
    exact he
  have hzmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp result
  exact ⟨hd,hg,Eq.trans (hzmod.of_dvd dm) hz⟩

end Erdos424AdmissibleLifts

#print axioms Erdos424AdmissibleLifts.admissible
#print axioms Erdos424AdmissibleLifts.fibre
#print axioms Erdos424AdmissibleLifts.compatible
#print axioms Erdos424AdmissibleLifts.inadmissible
#print axioms Erdos424AdmissibleLifts.path_for_residue
