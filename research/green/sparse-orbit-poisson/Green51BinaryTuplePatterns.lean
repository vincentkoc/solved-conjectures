import Green51SparsePairExtensions

/-! # Representing binary vector tuples by subset sums -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51SparseOrbitCounts

variable {V : Type*} [AddCommGroup V] [Module F V]

noncomputable def assembly {r d : ℕ} (p : Fin r → Finset (Fin d)) (v : Fin d → V) :
    Fin r → V := fun i => ∑ j∈p i,v j

theorem binary_sum {ι : Type*} [Fintype ι] (v : ι → V) (x : V)
    (hx : x∈Submodule.span F (Set.range v)) : ∃ s : Finset ι,∑ i∈s,v i=x := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
  refine ⟨univ.filter (fun i => c i=1),?_⟩
  rw [sum_filter,←hc]
  apply sum_congr rfl
  intro i _
  have two (a : F) : a=0 ∨ a=1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases two (c i) with h|h <;> simp [h]

theorem basis_pattern {r : ℕ} (x : Fin r → V) :
    ∃ d, d=Module.finrank F (Submodule.span F (Set.range x)) ∧
      ∃ b : Fin d ↪ Fin r, LinearIndependent F (x ∘ b) ∧
        ∃ p : Fin r → Finset (Fin d),x=assembly p (x ∘ b) := by
  classical
  obtain ⟨κ,a,inj,hs,ind⟩ := exists_linearIndependent' F x
  letI : Finite κ := Finite.of_injective a inj
  letI := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let b : Fin (Fintype.card κ) ↪ Fin r := ⟨a ∘ e.symm,inj.comp e.symm.injective⟩
  have rangeB : Set.range (x ∘ b)=Set.range (x ∘ a) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e i,by simp [b,Function.comp_def]⟩
  refine ⟨_,?_,b,ind.comp e.symm e.symm.injective,?_⟩
  · rw [←hs,finrank_span_eq_card ind]
  have ex (i : Fin r) : ∃ s : Finset (Fin (Fintype.card κ)),∑ j∈s,(x ∘ b) j=x i := by
    apply binary_sum
    rw [rangeB,hs]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose p hp using ex
  exact ⟨p,funext fun i => (hp i).symm⟩

theorem nonsingleton_pattern {r d : ℕ} (lt : d < r) (p : Fin r → Finset (Fin d))
    (v : Fin d → V) (distinct : Function.Injective (assembly p v))
    (nz : ∀ i,assembly p v i ≠ 0) : ∃ i,2≤(p i).card := by
  classical
  by_contra! small
  have ex (i : Fin r) : ∃ a : Fin d,assembly p v i=v a := by
    have pos : 0 < (p i).card := by
      by_contra! h
      have emp : p i=∅ := card_eq_zero.mp (by omega)
      exact nz i (by simp [assembly,emp])
    obtain ⟨a,h⟩ := card_eq_one.mp (show (p i).card=1 by have := small i; omega)
    exact ⟨a,by simp [assembly,h]⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j h
    exact distinct ((hf i).trans ((congrArg v h).trans (hf j).symm))
  have bad := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at bad
  omega

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.assembly
#print axioms Green51SparseOrbitCounts.binary_sum
#print axioms Green51SparseOrbitCounts.basis_pattern
#print axioms Green51SparseOrbitCounts.nonsingleton_pattern
