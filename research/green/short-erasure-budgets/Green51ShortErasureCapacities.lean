import Green51ShearParityChecks

/-! # Exact binary generator budgets for zero through three erasures -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ShearErasureCodes
open scoped Classical

namespace Green51ShortErasureBudgets

def feasible (n s d : ℕ) := ∃ B : Fin n → Bits s, codeDistanceAbove B d

theorem empty_messages (n d : ℕ) : feasible n 0 d := by
  refine ⟨0,?_⟩
  intro φ non
  have sub : φ=0 := by
    apply LinearMap.ext
    intro x
    have z : x=0 := funext fun j => j.elim0
    change φ x=0
    rw [z,map_zero]
  exact (non sub).elim

theorem no_erasure (n s : ℕ) : feasible n s 0 ↔ s≤n := by
  rw [feasible,matrix_iff_checks]
  refine ⟨And.left, fun h => ⟨h,0,?_⟩⟩
  intro D ne small
  have := card_pos.mpr ne
  omega

theorem one_erasure {n s : ℕ} (positive : 0<s) : feasible n s 1 ↔ s<n := by
  constructor
  · rintro ⟨B,good⟩
    obtain ⟨le,H,det⟩ := quotient_columns B good
    by_contra! hn
    have eq : n-s=0 := by omega
    have z : Fin n := ⟨0,by omega⟩
    have non := det {z} (by simp) (by simp)
    have zero : H z=0 := funext (fun j => by have := j.isLt;omega)
    simpa [zero] using non
  · intro le
    let H : Fin n → Bits 1 := fun _ _ => 1
    apply generators_of_checks H _ (by omega)
    intro D ne h
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show D.card=1 by have := card_pos.mpr ne;omega)
    simp only [sum_singleton]
    intro zero
    have e := congrFun zero 0
    exact one_ne_zero e

theorem two_erasures (n s : ℕ) : feasible n s 2 ↔ s≤n ∧ n+1≤2^(n-s) := by
  rw [feasible,matrix_iff_checks,pair_syndrome_iff]

theorem three_erasures {n s : ℕ} (positive : 0<s) : feasible n s 3 ↔ s≤n ∧ 2*n≤2^(n-s) := by
  rw [feasible,matrix_iff_checks]
  constructor
  · rintro ⟨le,H,good⟩
    exact ⟨le,triple_length H (positive.trans_le le) good⟩
  · rintro ⟨le,bound⟩
    have red : 0<n-s := by
      by_contra! hn
      rw [show n-s=0 by omega,pow_zero] at bound
      omega
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero red.ne'
    rw [hb,pow_succ] at bound
    rw [hb]
    exact ⟨le,(triple_syndrome_iff n b (positive.trans_le le)).2 (by omega)⟩

end Green51ShortErasureBudgets

#print axioms Green51ShortErasureBudgets.feasible
#print axioms Green51ShortErasureBudgets.empty_messages
#print axioms Green51ShortErasureBudgets.no_erasure
#print axioms Green51ShortErasureBudgets.one_erasure
#print axioms Green51ShortErasureBudgets.two_erasures
#print axioms Green51ShortErasureBudgets.three_erasures
