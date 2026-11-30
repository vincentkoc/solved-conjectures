import Mathlib

/-! A nonsplit separable local fibre with all but two roots rational supplies a global transposition. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial Polynomial.Gal MulAction
open scoped Classical
noncomputable section

theorem swap_of_fixed_embedding {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    (g : Equiv.Perm V) (ne : g≠1) (e : I ↪ V) (fixed : ∀ i, g (e i)=e i)
    (sz : Fintype.card V≤Fintype.card I+2) : g.IsSwap := by
  classical
  let S := Finset.univ.map e
  have dis : Disjoint g.support S := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact (Equiv.Perm.mem_support.mp hx) (fixed i)
  have h := Finset.card_le_univ (g.support∪S)
  rw [Finset.card_union_of_disjoint dis,show S.card=Fintype.card I by simp [S]] at h
  exact Equiv.Perm.card_support_eq_two.mp (le_antisymm (by omega) (Equiv.Perm.two_le_card_support_of_ne_one ne))

theorem local_nontrivial {D : Type*} [Field D] {q : D[X]} (sep : q.Separable) (ns : ¬q.Splits) :
    ∃ σ : q.Gal, σ≠1 := by
  classical
  have h : 1 < Module.finrank D q.SplittingField := by
    by_contra! low
    have pos : 0<Module.finrank D q.SplittingField := Module.finrank_pos
    have bij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (show Module.finrank D q.SplittingField=1 by omega)
    exact ns (Splits.of_splits_map_of_injective bij.1 (SplittingField.splits q) (fun x _ => bij.2 x))
  rw [←Gal.card_of_separable sep,Nat.card_eq_fintype_card] at h
  let : Nontrivial q.Gal := Fintype.one_lt_card_iff_nontrivial.mp h
  exact exists_ne 1

theorem transposition_of_local_roots {F D : Type*} [Field F] [Field D] [Algebra F D]
    {p : F[X]} (sep : p.Separable) (pn : p≠0) (ns : ¬(p.map (algebraMap F D)).Splits)
    (S : Finset D) (roots : ∀ x∈S, p.aeval x=0) (sz : p.natDegree≤S.card+2) :
    ∃ g : p.Gal, (MulAction.toPermHom p.Gal (p.rootSet p.SplittingField) g).IsSwap := by
  classical
  let q := p.map (algebraMap F D)
  let E := q.SplittingField
  have towerEq : p.map (algebraMap F E)=q.map (algebraMap D E) := by
    rw [IsScalarTower.algebraMap_eq F D E,←map_map]
  let : Fact ((p.map (algebraMap F E)).Splits) := ⟨towerEq ▸ SplittingField.splits q⟩
  obtain ⟨σ,nσ⟩ := local_nontrivial (q:=q) sep.map ns
  let g := Gal.restrict p E (σ.restrictScalars F)
  let e := Gal.rootsEquivRoots p E
  let τ := MulAction.toPermHom p.Gal (p.rootSet p.SplittingField) g
  have act (x : p.rootSet p.SplittingField) : (e (τ x) : E)=σ (e x) := by
    have h := Gal.restrict_smul (p:=p) (σ.restrictScalars F) (e x)
    change (e (g • x) : E)=σ (e x)
    change (g • e x : p.rootSet E).val=σ (e x) at h
    rw [Gal.smul_def] at h
    simpa only [e,Equiv.symm_apply_apply] using h
  have ne : τ≠1 := by
    intro one
    apply nσ
    apply Gal.ext
    intro x hx
    have hx' : x∈p.rootSet E := by
      rw [mem_rootSet_of_ne pn,← eval_map_algebraMap,towerEq,eval_map_algebraMap]
      exact (mem_rootSet.mp hx).2
    have h := act (e.symm ⟨x,hx'⟩)
    change σ x=x
    simpa only [one,Equiv.Perm.one_apply,Equiv.apply_symm_apply] using h.symm
  let imageRoot (x : S) : p.rootSet E := ⟨algebraMap D E x.val,by
    rw [mem_rootSet_of_ne pn,aeval_algebraMap_apply]
    simp [roots x x.2]⟩
  let i : S ↪ (p.rootSet p.SplittingField) := ⟨fun x => e.symm (imageRoot x),fun x y h =>
    Subtype.ext ((algebraMap D E).injective (congrArg Subtype.val (e.symm.injective h)))⟩
  refine ⟨g,swap_of_fixed_embedding τ ne i (fun x => e.injective (Subtype.ext ?_)) ?_⟩
  · rw [act]
    change σ (e (e.symm (imageRoot x)))=(e (e.symm (imageRoot x)) : E)
    rw [Equiv.apply_symm_apply]
    exact σ.commutes x.val
  · rw [card_rootSet_eq_natDegree sep (SplittingField.splits p),Fintype.card_coe]
    exact sz

#print axioms transposition_of_local_roots
end
end CunninghamChain.JonesMonodromy
