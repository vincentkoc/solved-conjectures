import ThetaPairwiseResidueTables
import Mathlib.Data.Nat.ModEq

/-! Joint periodicity is exactly access to the two separate residues, including shared prime factors. -/
noncomputable section
namespace Arxiv.«2501.03234».ThetaPairwiseLookupTables
open ThetaPeriodMeans (OnMod)
open ThetaPairwiseResidueTables (joint)

theorem joint_iff (z : ℕ × ℕ) (g : ℕ → ℝ) :
    OnMod (joint z) g ↔ ∃ table : ℕ → ℕ → ℝ,∀ p,g p=table (p%z.1) (p%z.2) := by
  classical
  constructor
  · intro per
    let table (i j : ℕ) := if h : ∃ n : ℕ,n%z.1=i ∧ n%z.2=j then g h.choose else 0
    refine ⟨table,?_⟩
    intro p
    have ex : ∃ n : ℕ,n%z.1=p%z.1 ∧ n%z.2=p%z.2 := ⟨p,rfl,rfl⟩
    simp only [table,dif_pos ex]
    have e : ex.choose ≡ p [MOD joint z] := Nat.mod_lcm ex.choose_spec.1 ex.choose_spec.2
    exact (per p).symm.trans ((congrArg g e.symm).trans (per ex.choose))
  · rintro ⟨table,e⟩ p
    rw [e (p%joint z),e p]
    simp only [joint,Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_left _ _),Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_right _ _)]

end Arxiv.«2501.03234».ThetaPairwiseLookupTables
#print axioms Arxiv.«2501.03234».ThetaPairwiseLookupTables.joint_iff
