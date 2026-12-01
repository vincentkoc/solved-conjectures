import Erdos722RecoveringFoldedPoles
import Erdos722ReciprocalAdditiveMaps

/-! A normalized point map is determined algebraically by two specified quadruple systems. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint HoleGeometry
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

def carriesRow (e : Equiv.Perm K) (s t : OnePoint K) : Prop :=
  ∀ B : Finset K,B∈row s → B.map e.toEmbedding∈row t

omit [CharP K 2] in
theorem finite_flat {x y z : K} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ({0,x,y,z} : Finset K)∈row (∞ : OnePoint K) ↔ x+y+z=0 := by
  rw [mem_row]
  simp [coordinates,hx.symm,hy.symm,hz.symm,hxy,hxz,hyz,add_assoc]

theorem affine_row_add (e : Equiv.Perm K) (atZero : e 0=0) (maps : carriesRow e ∞ ∞) (x y : K) :
    e (x+y)=e x+e y := by
  by_cases hx : x=0
  · simp [hx,atZero]
  by_cases hy : y=0
  · simp [hy,atZero]
  by_cases xy : x=y
  · simp [xy,atZero,CharTwo.add_self_eq_zero]
  have hz : x+y≠0 := fun h ↦ xy (CharTwo.add_eq_zero.mp h)
  have xz : x≠x+y := fun h ↦ hy (add_left_cancel (a:=x) (by simpa using h.symm))
  have yz : y≠x+y := fun h ↦ hx (add_right_cancel (b:=y) (by simpa using h.symm))
  have h := maps _ ((finite_flat hx hy hz xy xz yz).mpr (CharTwo.add_self_eq_zero (x+y)))
  simp only [map_insert,map_singleton,Equiv.coe_toEmbedding,atZero] at h
  have nz {a : K} (ha : a≠0) : e a≠0 := atZero ▸ e.injective.ne ha
  exact (CharTwo.add_eq_zero.mp ((finite_flat (nz hx) (nz hy) (nz hz)
    (e.injective.ne xy) (e.injective.ne xz) (e.injective.ne yz)).mp h)).symm

def invertedMap (e : Equiv.Perm K) := ((Equiv.inv K).trans e).trans (Equiv.inv K)

omit [DecidableEq K] [CharP K 2] in
theorem inverse_chart_row (B : Finset K) :
    B.map (Equiv.inv K).toEmbedding∈row (↑(0:K) : OnePoint K) ↔ B∈row (∞ : OnePoint K) := by
  simp only [mem_row,card_map,sum_map]
  change (_ ∧ (∑ x∈B,(x⁻¹-0)⁻¹)=0) ↔ _ ∧ (∑ x∈B,x)=0
  simp

omit [DecidableEq K] [CharP K 2] in
theorem inverse_chart_affine (B : Finset K) :
    B.map (Equiv.inv K).toEmbedding∈row (∞ : OnePoint K) ↔ B∈row (↑(0:K) : OnePoint K) := by
  simp only [mem_row,card_map,sum_map]
  change (_ ∧ (∑ x∈B,x⁻¹)=0) ↔ _ ∧ (∑ x∈B,(x-0)⁻¹)=0
  simp

omit [DecidableEq K] [CharP K 2] in
theorem inverted_row (e : Equiv.Perm K) (h : carriesRow e (↑(0:K)) (↑(0:K))) :
    carriesRow (invertedMap e) ∞ ∞ := by
  intro B hb
  have h' := (inverse_chart_affine _).mpr (h _ ((inverse_chart_row B).mpr hb))
  have emb : (invertedMap e).toEmbedding =
      ((Equiv.inv K).toEmbedding.trans e.toEmbedding).trans (Equiv.inv K).toEmbedding := by ext; rfl
  rw [emb,←map_map,←map_map]
  exact h'

/-- Fixing zero and one and carrying the blocks of these two rows forward suffices. -/
theorem normalized_two_rows (e : Equiv.Perm K) (e0 : e 0=0) (e1 : e 1=1)
    (aff : carriesRow e ∞ ∞) (inv : carriesRow e (↑(0:K)) (↑(0:K))) :
    ∃ σ : K ≃+* K,∀ x,e x=σ x := by
  let f : K ≃+ K := { toEquiv:=e, map_add':=affine_row_add e e0 aff }
  have iz : invertedMap e 0=0 := by change (e (0:K)⁻¹)⁻¹=0; simp [e0]
  let g : K ≃+ K := { toEquiv:=invertedMap e, map_add':=affine_row_add _ iz (inverted_row e inv) }
  have hr (x : K) : g x⁻¹=(f x)⁻¹ := by change (e (x⁻¹)⁻¹)⁻¹=(e x)⁻¹; rw [inv_inv]
  exact ⟨fieldEquivOfReciprocal f g hr e1 finite_squares,fun _ ↦ rfl⟩

#print axioms finite_flat
#print axioms affine_row_add
#print axioms inverse_chart_row
#print axioms inverse_chart_affine
#print axioms inverted_row
#print axioms normalized_two_rows
end Erdos722.FoldedSystems
