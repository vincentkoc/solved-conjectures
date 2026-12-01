import Green51CubicSingleCompanion

/-! # Leading-coefficient alternatives for a minimum family of cubic graph sumsets -/

open scoped Pointwise

open Finset Polynomial Green51FibreGraphs Green51CubicOmissions
open scoped Classical Pointwise

namespace Green51CubicRigidity

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem polynomial_alternatives {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (large : 2 ≤ m)
    (P : Fin (m+1) → K[X]) (deg : ∀ i,(P i).natDegree ≤ 3)
    (cover : ∀ h : K,h≠0 → ∀ v : K,∃ i x,(P i).eval x+(P i).eval (x+h)=v) :
    let I := {i // (P i).coeff 3≠0}
    let J := {i // (P i).coeff 3=0}
    let u (i : I) := (P i.val).coeff 3
    let b (i : I) := (P i.val).coeff 2
    let a (i : I) := (P i.val).coeff 1
    (Fintype.card J=0 ∧ ∀ i j,u i=u j) ∨
    (Fintype.card J=1 ∧ Fintype.card I=m ∧ Function.Surjective (vertical (phases u b a))) := by
  classical
  let I := {i // (P i).coeff 3≠0}
  let J := {i // (P i).coeff 3=0}
  let u (i : I) := (P i.val).coeff 3
  let b (i : I) := (P i.val).coeff 2
  let a (i : I) := (P i.val).coeff 1
  let z (i : I) := (P i.val).coeff 0
  let d (j : J) := (P j.val).coeff 2
  let e (j : J) := (P j.val).coeff 1
  have size : Fintype.card I+Fintype.card J=m+1 := by
    have eq := Fintype.card_congr (Equiv.sumCompl (fun i => (P i).coeff 3=0))
    simpa [Fintype.card_sum,I,J,add_comm] using eq
  apply classify_counts u b a z d e (fun i => i.property) (odd_trace dim odd) dim large size.le
  intro h hn v
  obtain ⟨i,x,eq⟩ := cover h hn v
  rw [polynomial_eval _ (deg i),polynomial_eval _ (deg i)] at eq
  by_cases zero : (P i).coeff 3=0
  · rw [zero,affine_derivative] at eq
    exact Or.inr ⟨⟨i,zero⟩,eq⟩
  · exact Or.inl ⟨⟨i,zero⟩,x,eq⟩


theorem independent_with_zero {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) :
    ∃ u : Fin m → K,(∀ i,u i≠0) ∧
      Function.Bijective (vertical (phases u (fun _ => 0) (fun _ => 0))) ∧
      mixed_cover u (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ : Unit => 0) (fun _ => 0) := by
  classical
  let E : K ≃ₗ[F] Cube m := LinearEquiv.ofFinrankEq (R := F) _ _ (by
    change Module.finrank F K=Module.finrank F (Cube m)
    simp [Cube,dim])
  let Q := Algebra.trace F K
  have rows (i : Fin m) : ∃ c : K,∀ x : K,E x i=Q (c*x) :=
    Green51GoldForms.represent Q (Algebra.trace_ne_zero F K) ((LinearMap.proj i).comp E.toLinearMap)
  choose c spec using rows
  have nc (i : Fin m) : c i≠0 := by
    intro bad
    have h := spec i (E.symm (fun _ => 1))
    rw [E.apply_symm_apply,bad,zero_mul,map_zero] at h
    exact one_ne_zero h
  let u (i : Fin m) := (c i)⁻¹
  have non (i : Fin m) : u i≠0 := inv_ne_zero (nc i)
  let L := phases u (fun _ => 0) (fun _ => 0)
  have act (v : K) : vertical L v=E v := by
    funext i
    change Algebra.trace F K ((v+0*0+0*0^2)/((c i)⁻¹))=E v i
    simpa [Q,mul_comm] using (spec i v).symm
  have bij : Function.Bijective (vertical L) := by
    change Function.Bijective (fun x => vertical L x)
    simpa only [act] using E.bijective
  refine ⟨u,non,bij,(single_exact u (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0 non (odd_trace dim odd) bij).mpr ?_⟩
  intro s
  funext i
  change Algebra.trace F K (((0*s+0*s^2)+0*s+0*s^2)/u i)=0
  simp

end Green51CubicRigidity

#print axioms Green51CubicRigidity.polynomial_alternatives
#print axioms Green51CubicRigidity.independent_with_zero
