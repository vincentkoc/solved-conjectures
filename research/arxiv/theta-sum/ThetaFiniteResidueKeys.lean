import ThetaFixedOrderConductorPacking
import ThetaPeriodMeans

/-! A real function has access to the listed residue coordinates exactly when it is periodic at their least common multiple. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaFiniteResidueKeys
open ThetaPeriodMeans (OnMod)

lemma combined {a b : ℕ} (s : Finset ℕ) (eq : ∀ d∈s,a ≡ b [MOD d]) : a ≡ b [MOD s.lcm id] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert d s hd ih =>
    rw [lcm_insert]
    exact Nat.mod_lcm (eq _ (mem_insert_self _ _)) (ih fun i m => eq _ (mem_insert_of_mem m))

def key (s : Finset ℕ) (n : ℕ) (d : s) := n%d.val

theorem table_iff (s : Finset ℕ) (g : ℕ → ℝ) : OnMod (s.lcm id) g ↔
    ∃ table : (s → ℕ) → ℝ,∀ n,g n=table (key s n) := by
  classical
  constructor
  · intro per
    let tab (k : s → ℕ) := if h : ∃ n,key s n=k then g h.choose else 0
    refine ⟨tab,?_⟩
    intro n
    have ex : ∃ p,key s p=key s n := ⟨n,rfl⟩
    simp only [tab,dif_pos ex]
    have e : ex.choose ≡ n [MOD s.lcm id] := combined s fun d m => congrFun ex.choose_spec ⟨d,m⟩
    exact (per n).symm.trans ((congrArg g e.symm).trans (per ex.choose))
  · rintro ⟨tab,ht⟩ n
    rw [ht (n%s.lcm id),ht n]
    congr 1
    funext d
    exact Nat.mod_mod_of_dvd _ (dvd_lcm (f:=id) d.prop)

end Arxiv.«2501.03234».ThetaFiniteResidueKeys
#print axioms Arxiv.«2501.03234».ThetaFiniteResidueKeys.table_iff
