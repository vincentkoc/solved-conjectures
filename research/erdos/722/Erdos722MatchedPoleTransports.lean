import Erdos722FoldedSemilinearGroup

/-! Translating one finite-row image for additive maps of a binary field. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

omit [DecidableEq K] in
theorem carries_iff {e : Equiv.Perm K} {s t : OnePoint K} (h : carriesRow e s t) (B : Finset K) :
    B.map e.toEmbedding∈row t ↔ B∈row s := by
  classical
  let f (C : Finset K) := C.map e.toEmbedding
  have inj : Function.Injective f := Finset.map_injective _
  have sub : (row s).image f ⊆ row t := by
    intro A hA
    obtain ⟨C,hC,he⟩ := mem_image.mp hA
    exact he ▸ h C hC
  have cmp : (row t).card≤((row s).image f).card := by
    rw [card_image_of_injective _ inj]
    have hs := row_size s
    have ht := row_size t
    omega
  rw [←eq_of_subset_of_card_le sub cmp]
  refine ⟨fun hb ↦ ?_,fun hb ↦ mem_image_of_mem f hb⟩
  obtain ⟨C,hC,same⟩ := mem_image.mp hb
  exact inj same ▸ hC

omit [DecidableEq K] in
theorem shift_row (u t : K) : carriesRow (affinePerm (1:K) u one_ne_zero) (↑t) (↑(t+u)) := by
  have h := affine_carries (1:K) u one_ne_zero (↑t)
  change carriesRow (affinePerm (1:K) u one_ne_zero) (↑t) (↑(1*t+u)) at h
  simpa only [one_mul] using h

omit [DecidableEq K] in
theorem translate_finite_carries (e : Equiv.Perm K) (add : ∀ x y,e (x+y)=e x+e y)
    {s : K} (zeroRow : carriesRow e (↑(0:K)) (↑s)) (t : K) : carriesRow e (↑t) (↑(s+e t)) := by
  let pre := affinePerm (1:K) (-t) one_ne_zero
  let post := affinePerm (1:K) (e t) one_ne_zero
  have eq : (pre.trans e).trans post=e := by
    ext x
    change 1*e (1*x+ -t)+e t=e x
    rw [one_mul,one_mul,add,CharTwo.neg_eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have first : carriesRow pre (↑t) (↑(0:K)) := by simpa using shift_row (-t) t
  have last : carriesRow post (↑s) (↑(s+e t)) := shift_row (e t) s
  simpa only [eq] using carries_trans (carries_trans first zeroRow) last

omit [DecidableEq K] in
theorem additive_covers (e : Equiv.Perm K) (aff : carriesRow e ∞ ∞)
    (add : ∀ x y,e (x+y)=e x+e y) {s : K} (zeroRow : carriesRow e (↑(0:K)) (↑s)) : mapsCover e := by
  intro t
  cases t with
  | infty => exact ⟨∞,carries_iff aff⟩
  | coe t => exact ⟨↑(s+e t),carries_iff (translate_finite_carries e add zeroRow t)⟩

omit [DecidableEq K] [CharP K 2] in
theorem cover_trans {e f : Equiv.Perm K} (h : mapsCover e) (k : mapsCover f) : mapsCover (e.trans f) := by
  intro t
  obtain ⟨s,hs⟩ := h t
  obtain ⟨r,hr⟩ := k s
  refine ⟨r,fun B ↦ ?_⟩
  have emb : (e.trans f).toEmbedding=e.toEmbedding.trans f.toEmbedding := by ext; rfl
  rw [emb,←map_map]
  exact (hr _).trans (hs B)

theorem normalize_affine_row (e : Equiv.Perm K) (aff : carriesRow e ∞ ∞) :
    ∃ (g : Equiv.Perm K) (a b : K) (ha : a≠0), e=g.trans (affinePerm a b ha) ∧
      g 0=0 ∧ g 1=1 ∧ carriesRow g ∞ ∞ ∧ ∀ x y,g (x+y)=g x+g y := by
  let a := e 1-e 0
  have ha : a≠0 := sub_ne_zero.mpr (e.injective.ne one_ne_zero)
  let g := e.trans (affinePerm a⁻¹ (-(a⁻¹*e 0)) (inv_ne_zero ha))
  have g0 : g 0=0 := by change a⁻¹*e 0+ -(a⁻¹*e 0)=0; simp
  have g1 : g 1=1 := by
    change a⁻¹*e 1+ -(a⁻¹*e 0)=1
    rw [←sub_eq_add_neg,←mul_sub]
    exact inv_mul_cancel₀ ha
  have ag : carriesRow g ∞ ∞ := carries_trans aff (affine_carries _ _ (inv_ne_zero ha) ∞)
  refine ⟨g,a,e 0,ha,?_,g0,g1,ag,affine_row_add g g0 ag⟩
  ext x
  change e x=a*(a⁻¹*e x+ -(a⁻¹*e 0))+e 0
  rw [←sub_eq_add_neg,←mul_sub,←mul_assoc,mul_inv_cancel₀ ha,one_mul,sub_add_cancel]

#print axioms carries_iff
#print axioms shift_row
#print axioms translate_finite_carries
#print axioms additive_covers
#print axioms cover_trans
#print axioms normalize_affine_row
end Erdos722.FoldedSystems
