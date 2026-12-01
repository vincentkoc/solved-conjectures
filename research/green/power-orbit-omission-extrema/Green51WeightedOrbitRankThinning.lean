import Green51PowerOrbitRowMultiplicity
import Green51StrictPowerOrbitCut

/-! # trading one binary dimension for a strict halving of a weighted orbit -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51PowerOrbitOptima

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def traceTest (c : K) : K →ₗ[F] F := (Algebra.trace F K).comp (LinearMap.mulRight F c)

theorem one_codimension (U : Submodule F K) (l : K →ₗ[F] F) :
    Module.finrank F (K ⧸ (U ⊓ l.ker)) ≤ Module.finrank F (K ⧸ U)+1 := by
  have old := U.finrank_quotient_add_finrank
  have next := (U ⊓ l.ker).finrank_quotient_add_finrank
  have dims := U.finrank_sup_add_finrank_inf_eq l.ker
  have top := Submodule.finrank_le (U ⊔ l.ker)
  have rk := l.finrank_range_add_finrank_ker
  have bound : Module.finrank F l.range ≤ 1 := by simpa using Submodule.finrank_le l.range
  omega

theorem cut_rows (P : K → K) (U : Submodule F K) (c : K) :
    rows P (U ⊓ (traceTest c).ker)=(rows P U).filter (fun h => Algebra.trace F K (P h*c)=0) := by
  ext h
  change (h∈(univ.filter (fun h : K => h≠0 ∧ P h∈U ⊓ (traceTest c).ker))) ↔ _
  simp only [rows,mem_filter,mem_univ,true_and,Submodule.mem_inf,LinearMap.mem_ker,traceTest,LinearMap.comp_apply,LinearMap.mulRight_apply]
  tauto

theorem thin_one (P : K → K) (nz : ∀ h : K,h≠0 → P h≠0) (U : Submodule F K) :
    ∃ V : Submodule F K,Module.finrank F (K ⧸ V) ≤ Module.finrank F (K ⧸ U)+1 ∧
      2*(rows P V).card ≤ (rows P U).card ∧ ((rows P U).Nonempty → 2*(rows P V).card < (rows P U).card) := by
  classical
  by_cases has : (rows P U).Nonempty
  · have nonzero : ∀ h∈rows P U,P h≠0 := fun h ins => nz h (mem_filter.mp ins).2.1
    obtain ⟨c,cut⟩ := strict_half P (rows P U) has nonzero
    rw [←cut_rows] at cut
    exact ⟨_,one_codimension U (traceTest c),cut.le,fun _ => cut⟩
  · refine ⟨U,by omega,?_,fun x => (has x).elim⟩
    rw [not_nonempty_iff_eq_empty.mp has]
    simp

theorem thin_budget (P : K → K) (nz : ∀ h : K,h≠0 → P h≠0) (t : ℕ) (U : Submodule F K) :
    ∃ V : Submodule F K,Module.finrank F (K ⧸ V) ≤ Module.finrank F (K ⧸ U)+t ∧
      2^t*(rows P V).card ≤ (rows P U).card ∧
      (0 < t → (rows P U).Nonempty → 2^t*(rows P V).card < (rows P U).card) := by
  induction t generalizing U with
  | zero => exact ⟨U,by simp,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨W,dw,weak,strong⟩ := thin_one P nz U
    obtain ⟨V,dv,smaller,_⟩ := ih W
    have doubled := Nat.mul_le_mul_left 2 smaller
    have mul : 2^(t+1)*(rows P V).card = 2*(2^t*(rows P V).card) := by rw [pow_succ];ring
    refine ⟨V,by omega,?_,?_⟩
    · rw [mul];exact doubled.trans weak
    · intro _ has;rw [mul];exact doubled.trans_lt (strong has)

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.one_codimension
#print axioms Green51PowerOrbitOptima.cut_rows
#print axioms Green51PowerOrbitOptima.thin_one
#print axioms Green51PowerOrbitOptima.thin_budget
