import Green53DualMedianShifts
import Green53TypicalCoordinateBases

/-! # Random coordinate systems satisfying any fixed dual distance test -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Filter Topology Green53WalshSyndromeCounts Green53SparseFrameReadings Green53BasisHoles
open scoped Classical
variable {K n:ℕ}

theorem form_total (b:Fin K→Frame n) (T:Finset (Fin K×Fin n)) :
    form (∑ e∈T,row (b e.1) e.2)=∑ e∈T,readings b e := by
  classical
  induction T using Finset.induction_on with
  | empty => ext;simp [form]
  | insert e T off ih =>
    simp only [sum_insert off]
    rw [←ih]
    apply LinearMap.ext
    intro x
    change form (row (b e.1) e.2 + ∑ j∈T,row (b j.1) j.2) x=
      readings b e x+form (∑ j∈T,row (b j.1) j.2) x
    rw [show readings b e x=b e.1 x e.2 by rfl,←row_eval]
    simp [form,add_mul,sum_add_distrib]

theorem free_readings (b:Fin K→Frame n) (d:ℕ) :
    short_relation_free (readings b) d → frameRelations b d := by
  intro h T live sz zero
  apply h T live sz
  rw [←form_total,zero]
  ext;simp [form]

theorem exceptional_test (K:ℕ) (Q:(n:ℕ)→(Fin K→Frame n)→Prop)
    (d N:ℕ) (ok:∀ n≥N,∀ b,frameRelations b d→Q n b) :
    ∀ᶠ n in atTop,(univ.filter (fun b:Fin K→Frame n=>¬Q n b)).card * 2^(n/4-1) ≤
      Fintype.card (Fin K→Frame n) := by
  classical
  let s := 4*K
  have large : 4*K≤2^s := (show s<2^s from Nat.lt_two_pow_self).le
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 4,eventually_ge_atTop (4*(s*d))] with n nN n4 ns
  have sub : univ.filter (fun b:Fin K→Frame n=>¬Q n b) ⊆ exceptional_frames K n d := by
    intro b hb
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun rel=>(mem_filter.mp hb).2 (ok n nN b (free_readings b d rel))⟩
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (exponentially_few_bad_bases K n d s n4 large ns)

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.form_total
#print axioms Green53DualDistancePairs.free_readings
#print axioms Green53DualDistancePairs.exceptional_test
