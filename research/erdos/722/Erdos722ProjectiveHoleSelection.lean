import Erdos722QuarticInvolutionFixedPoints

/-! Exact projective selection criterion over arbitrary fields. -/

namespace Erdos722.HoleGeometry
open Matrix OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K]

theorem unique_hole [CharP K 2] (hsq : ∀ x : K, ∃ y, y^2 = x)
    {B : Finset (OnePoint K)} (hb : B.card = 4) : ∃! t, centered t B := by
  obtain ⟨g,a,h0,h1,rfl⟩ := quartet_normal_form hb
  obtain ⟨s,hs⟩ := hsq a
  refine ⟨g • (↑s : OnePoint K), (centered_move _ _ _).mpr ((normalized_center h0 h1 s).mpr hs), ?_⟩
  intro u hu
  obtain ⟨t,ht⟩ := (MulAction.toPerm g).surjective u
  change g • t = u at ht
  rw [← ht] at hu ⊢
  have hc := (centered_move _ _ _).mp hu
  cases t with
  | infty => exact (center_omitted hc (by simp [quartet])).elim
  | coe t =>
    have ht2 := (normalized_center h0 h1 t).mp hc
    have ht' : t = s := by
      simpa only [sq_eq_sq_iff_eq_or_eq_neg, CharTwo.neg_eq, or_self] using ht2.trans hs.symm
    rw [ht']

/-- Over a perfect binary field the forced hole is projectively equivariant. -/
theorem exists_hole_selection [CharP K 2] (hsq : ∀ x : K, ∃ y, y^2 = x) :
    ∃ f : Finset (OnePoint K) → OnePoint K, equivariantSelection f ∧
      ∀ B, B.card = 4 → centered (f B) B := by
  classical
  let f (B : Finset (OnePoint K)) : OnePoint K :=
    if h : B.card = 4 then (unique_hole hsq h).choose else ∞
  have belongs (B : Finset (OnePoint K)) (hb : B.card = 4) : centered (f B) B := by
    simpa only [f, dif_pos hb] using (unique_hole hsq hb).choose_spec.1
  refine ⟨f, ?_, belongs⟩
  intro g B hb
  have hm : (move g B).card = 4 := by simpa [move] using hb
  exact (unique_hole hsq hm).unique (belongs _ hm) ((centered_move _ _ _).mpr (belongs B hb))

/-- A single equivariant point selection forces characteristic two and
surjectivity of squaring, provided the line has at least four points. -/
theorem selection_iff {a₀ : K} (h0 : a₀ ≠ 0) (h1 : a₀ ≠ 1) :
    (∃ f : Finset (OnePoint K) → OnePoint K, equivariantSelection f) ↔
    (2:K) = 0 ∧ ∀ a : K, ∃ t, t^2 = a := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨_,_,_,htwo⟩ := forced_quartet_point hf h0 h1
    refine ⟨htwo, fun a ↦ ?_⟩
    by_cases hz : a = 0
    · exact ⟨0, by simp [hz]⟩
    by_cases ho : a = 1
    · exact ⟨1, by simp [ho]⟩
    obtain ⟨t,_,ht,_⟩ := forced_quartet_point hf hz ho
    exact ⟨t,ht⟩
  · rintro ⟨htwo,hsq⟩
    have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr htwo
    obtain ⟨f,hf,_⟩ := exists_hole_selection hsq
    exact ⟨f,hf⟩

/-- Every equivariant point choice agrees on quartets with the affine-sum
construction, even if nothing was required about its incidences. -/
theorem selection_is_center [CharP K 2] {f : Finset (OnePoint K) → OnePoint K}
    (hf : equivariantSelection f) {B : Finset (OnePoint K)} (hb : B.card = 4) :
    centered (f B) B := by
  obtain ⟨g,a,hz,ho,rfl⟩ := quartet_normal_form hb
  rw [hf g _ (quartet_card hz ho), centered_move]
  obtain ⟨t, ht, hs, _⟩ := forced_quartet_point hf hz ho
  rw [ht, normalized_center hz ho]
  exact hs

#print axioms unique_hole
#print axioms selection_iff
#print axioms selection_is_center
end Erdos722.HoleGeometry
