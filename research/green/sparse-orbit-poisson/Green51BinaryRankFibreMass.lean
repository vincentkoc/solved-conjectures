import Green51CubicTraceKernel
import Green51RankStratifiedPatternCounts

/-! # Mass of an affine fibre at a specified binary rank -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51SparseOrbitCounts

variable {V W : Type*} [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup W] [Module F W]

noncomputable def linearFibre (L : V →ₗ[F] W) (w : W) : Finset V :=
  univ.filter (fun v => L v=w)

theorem linear_fibre_mem (L : V →ₗ[F] W) (w : W) (u : V) :
    u∈linearFibre L w ↔ L u=w := by
  classical
  simp [linearFibre]

theorem attained_fibre (L : V →ₗ[F] W) (p : V) :
    (linearFibre L (L p)).card*2^(Module.finrank F L.range)=Fintype.card V := by
  classical
  have translate : (linearFibre L 0).card=(linearFibre L (L p)).card := by
    apply card_equiv (Equiv.addRight p)
    intro x
    simp [linearFibre,map_add]
  have kernel : (linearFibre L 0).card=2^Module.finrank F L.ker := by
    convert Green51CubicOmissions.zero_count L using 1 <;>
      first | rfl | (apply congrArg Finset.card; ext x; simp [linearFibre])
  rw [←translate,kernel,←pow_add,add_comm,
    L.finrank_range_add_finrank_ker,Module.card_eq_pow_finrank (K:=F),ZMod.card]

theorem bounded_fibre (L : V →ₗ[F] W) (w : W) :
    (linearFibre L w).card*2^(Module.finrank F L.range)≤Fintype.card V := by
  classical
  by_cases hit : w∈L.range
  · obtain ⟨p,rfl⟩ := hit
    exact (attained_fibre L p).le
  · have empty : linearFibre L w=∅ := eq_empty_iff_forall_notMem.mpr
        (fun x hx => hit ⟨x,(mem_filter.mp hx).2⟩)
    simp [empty]

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.linearFibre
#print axioms Green51SparseOrbitCounts.linear_fibre_mem
#print axioms Green51SparseOrbitCounts.attained_fibre
#print axioms Green51SparseOrbitCounts.bounded_fibre
