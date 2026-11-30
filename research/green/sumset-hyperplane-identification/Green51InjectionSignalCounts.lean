import Green51TransitiveFlatCarriers
import Green51BinaryFullRankProducts
import Green51RestrictedDualObservation

/-! # Counting injective binary linear maps with a specified nonzero output -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Finset Green53BasisHoles Green51AffineCountConcentration Module
open scoped Classical

theorem transport_vector {h : ℕ} {x y : Cube h} (hx : x≠0) (hy : y≠0) :
    ∃ g : Cube h ≃ₗ[ZMod 2] Cube h,g x=y := by
  let U := Submodule.span (ZMod 2) ({x}:Set (Cube h))
  let V := Submodule.span (ZMod 2) ({y}:Set (Cube h))
  have dim : finrank (ZMod 2) U=finrank (ZMod 2) V :=
    (finrank_span_singleton hx).trans (finrank_span_singleton hy).symm
  obtain ⟨g,hg⟩ := linear_transport U V dim
  have mem := (hg x).mp (Submodule.mem_span_singleton_self x)
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp mem
  have nz : z≠0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hx (g.injective (hz.symm.trans (map_zero g).symm))
  have one : z=1 := by fin_cases z <;> first | rfl | exact False.elim (nz rfl)
  exact ⟨g,by simpa [one] using hz.symm⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
abbrev Embed (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (h : ℕ) :=
  {f : V →ₗ[ZMod 2] Cube h // Function.Injective f}

theorem embedding_count (h : ℕ) (room : finrank (ZMod 2) V≤ h) :
    Nat.card (Embed V h)=∏ i : Fin (finrank (ZMod 2) V),(2^h-2^(i:ℕ)) := by
  let b := Module.finBasis (ZMod 2) V
  let e := b.constr (M':=Cube h) (ZMod 2)
  have crit (a : Fin (finrank (ZMod 2) V) → Cube h) : LinearIndependent (ZMod 2) a ↔ Function.Injective (e a) := by
    refine ⟨b.injective_constr_of_linearIndependent,?_⟩
    intro inj
    have li := b.linearIndependent.map' (e a) (LinearMap.ker_eq_bot.mpr inj)
    simpa only [Function.comp_def,e,Module.Basis.constr_basis] using li
  have id := Nat.card_congr (e.toEquiv.subtypeEquiv (p:=fun a : Fin (finrank (ZMod 2) V) → Cube h => LinearIndependent (ZMod 2) a) (q:=fun f : V →ₗ[ZMod 2] Cube h => Function.Injective f) crit)
  rw [←id,card_linearIndependent (K:=ZMod 2) (V:=Cube h) (by simpa [Cube] using room)]
  simp [Cube,ZMod.card]

attribute [local instance] matrixFintype

noncomputable def through {h : ℕ} (y : Cube h) := (univ : Finset (Embed V h)).filter (fun f => y∈Set.range f.val)

theorem embeddings_through {h : ℕ} {x y : Cube h} (hx : x≠0) (hy : y≠0) :
    (through (V:=V) x).card=(through (V:=V) y).card := by
  obtain ⟨g,move⟩ := transport_vector hx hy
  let e : Embed V h ≃ Embed V h :=
    { toFun := fun f => ⟨g.toLinearMap.comp f.val,g.injective.comp f.property⟩
      invFun := fun f => ⟨g.symm.toLinearMap.comp f.val,g.symm.injective.comp f.property⟩
      left_inv := fun f => Subtype.ext (LinearMap.ext (fun u => g.symm_apply_apply (f.val u)))
      right_inv := fun f => Subtype.ext (LinearMap.ext (fun u => g.apply_symm_apply (f.val u))) }
  unfold through
  rw [card_filter,card_filter]
  apply Fintype.sum_equiv e
  intro f
  have eq : x∈Set.range f.val ↔ y∈Set.range (e f).val := by
    constructor
    · rintro ⟨u,hu⟩;exact ⟨u,(congrArg g hu).trans move⟩
    · rintro ⟨u,hu⟩;exact ⟨u,g.injective (hu.trans move.symm)⟩
  by_cases ins : x∈Set.range f.val <;> simp only [ins,←eq,if_true,if_false]

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.transport_vector
#print axioms Green51AdaptiveFlatIdentification.embedding_count
#print axioms Green51AdaptiveFlatIdentification.embeddings_through
