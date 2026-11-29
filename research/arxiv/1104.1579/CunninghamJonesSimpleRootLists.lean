import Mathlib

/-! Finite enumerations of all the roots, with the multiplicities from
the monic polynomial identity. -/
namespace CunninghamChain.JonesDiscriminant
open Polynomial Finset
open scoped Polynomial

theorem enumerate_roots {P : ℂ[X]} (sp : P.Separable) :
    ∃ z : Fin P.natDegree → ℂ,Function.Injective z ∧ P.roots=univ.val.map z := by
  classical
  let s : Finset ℂ := ⟨P.roots,nodup_roots sp⟩
  have size : Fintype.card s=P.natDegree := by
    rw [Fintype.card_coe]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  let e := (Fintype.equivFinOfCardEq size).symm
  let z := fun i : Fin P.natDegree => (e i).val
  have inj : Function.Injective z := Subtype.val_injective.comp e.injective
  have eq : univ.map ⟨z,inj⟩=s := by
    ext a
    simp only [Finset.mem_map,mem_univ,true_and,Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i,rfl⟩;exact (e i).property
    · intro h
      exact ⟨e.symm ⟨a,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  exact ⟨z,inj,(congrArg Finset.val eq).symm⟩

theorem product_evaluation {P : ℂ[X]} (mon : P.Monic) {d : ℕ} {z : Fin d → ℂ}
    (roots : P.roots=univ.val.map z) (w : ℂ) :
    P.eval w=∏ i : Fin d,(w-z i) := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic mon,roots,Multiset.map_map]
  rfl

theorem auxiliary_roots {k : ℕ} (hk : 0<k) :
    ∃ u : Fin k → ℂ,Function.Injective u ∧
      (((X^k-1:ℤ[X]).map (Int.castRingHom ℂ)).roots=univ.val.map u) ∧
      (∀ j,‖u j‖=1) ∧ ∀ w : ℂ,(∏ j : Fin k,(w-u j))=w^k-1 := by
  classical
  let P : ℂ[X] := X^k-C 1
  have mon : P.Monic := monic_X_pow_sub_C _ hk.ne'
  have dg : P.natDegree=k := natDegree_X_pow_sub_C
  have sep : P.Separable := separable_X_pow_sub_C 1 (by exact_mod_cast hk.ne') one_ne_zero
  obtain ⟨v,inj,roots⟩ := enumerate_roots sep
  let e := finCongr dg.symm
  let u := v ∘ e
  have gr : P.roots=univ.val.map u := by
    rw [roots]
    have eq : (univ.map e.toEmbedding : Finset (Fin P.natDegree)) = univ := by ext; simp
    conv_lhs => rw [←eq]
    simp only [Finset.map_val,Multiset.map_map]
    rfl
  refine ⟨u,inj.comp e.injective,by simpa [P,map_sub,Polynomial.map_pow,map_X] using gr,?_,?_⟩
  · intro j
    have mem : u j∈P.roots := by rw [gr];exact Multiset.mem_map.mpr ⟨j,by simp,rfl⟩
    have h := isRoot_of_mem_roots mem
    change (X^k-C (1:ℂ)).eval (u j)=0 at h
    simp only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at h
    have nn := congrArg norm h
    rw [norm_pow,norm_one] at nn
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp (by simpa using nn)
  · intro w
    simpa [P] using (product_evaluation mon gr w).symm

#print axioms auxiliary_roots
end CunninghamChain.JonesDiscriminant
