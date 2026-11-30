import Green53ThinSyndromeSections
import Green53MinimalWordCoordinates

/-! # Encoding a blocked quotient alphabet by short lists in each section -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53SectionMaskCodimension
open scoped Classical
local notation "F" => ZMod 2

theorem pad_section {W : Type*} [DecidableEq W] [Nonempty W] (A : Finset W) {m : ℕ}
    (small : A.card≤ m) : ∃ u : Fin m→W,A⊆univ.image u := by
  classical
  let e := A.equivFin
  let u (i : Fin m) : W := if h : i.val<A.card then (e.symm ⟨i.val,h⟩).val else Classical.choice inferInstance
  refine ⟨u,?_⟩
  intro x hx
  let z : A := ⟨x,hx⟩
  let i := e z
  refine mem_image.mpr ⟨Fin.castLE small i,mem_univ _,?_⟩
  change (if h : i.val<A.card then (e.symm ⟨i.val,h⟩).val else _)=x
  rw [dif_pos i.isLt]
  exact congrArg Subtype.val (e.symm_apply_apply z)

noncomputable def table_mask {d s l : ℕ} (E : Cube s×Cube l→ₗ[F] Cube d)
    (t : Cube l→Fin (s+1)→Cube s) :=
  univ.image fun p : Cube l×Fin (s+1) => E (t p.1 p.2,p.1)

theorem table_size {d s l : ℕ} (E : Cube s×Cube l→ₗ[F] Cube d) (t : Cube l→Fin (s+1)→Cube s) :
    (table_mask E t).card≤(s+1)*2^l := by
  apply card_image_le.trans
  simp [Fintype.card_prod,Fintype.card_pi,ZMod.card,Nat.mul_comm]

theorem coded_alphabet {d s : ℕ} (hs : 3≤ s) (A : Finset (Cube d)) (zero : 0∈A)
    (full : Submodule.span F (A:Set (Cube d))=⊤) {w : Cube d} (miss : w∉(s-1) • A) :
    s≤d ∧ ∃ (E : (Cube s×Cube (d-s))≃ₗ[F] Cube d) (t : Cube (d-s)→Fin (s+1)→Cube s),
      A⊆table_mask E.toLinearMap t := by
  classical
  have len : s-1+1=s := by omega
  obtain ⟨v,short⟩ : ∃ v : Fin s→Cube d, shortest_word A v := by
    exact Eq.mp (congrArg (fun i : ℕ => ∃ v : Fin i→Cube d, shortest_word A v) len) (exact_length A zero full miss)
  obtain ⟨sd,E,coords⟩ := shortest_coordinates short
  let B (y : Cube (d-s)) := univ.filter fun x : Cube s => E (x,y)∈A
  have cap (y : Cube (d-s)) : (B y).card≤ s+1 := by
    have h := section_cap hs zero short (E (0,y))
    have eq (x : Cube s) : combine v x+E (0,y)=E (x,y) := by rw [←coords,←map_add]; simp
    simpa only [eq,B] using h
  choose t cover using fun y => pad_section (B y) (cap y)
  refine ⟨sd,E,t,?_⟩
  intro a ha
  let x := (E.symm a).1
  let y := (E.symm a).2
  have same : E (x,y)=a := E.apply_symm_apply a
  have hx : x∈B y := mem_filter.mpr ⟨mem_univ _,by change E (x,y)∈A; rw [same]; exact ha⟩
  obtain ⟨j,_,hj⟩ := mem_image.mp (cover y hx)
  refine mem_image.mpr ⟨(y,j),mem_univ _,?_⟩
  change E (t y j,y)=a
  rw [hj]
  exact same

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.pad_section
#print axioms Green53SectionMaskCodimension.table_mask
#print axioms Green53SectionMaskCodimension.table_size
#print axioms Green53SectionMaskCodimension.coded_alphabet
