import Erdos722ProjectiveHoleSelection
import Erdos722AffineFourPointFibers

/-! Each puncture carries the canonical Steiner incidence predicate. -/

namespace Erdos722.HoleGeometry
open OnePoint Matrix Finset
variable {K V : Type*} [Field K] [DecidableEq K]

theorem chart_exists (t : OnePoint K) : ∃ g : GL (Fin 2) K, g • t = ∞ := by
  cases t with
  | infty => exact ⟨1, one_smul _ _⟩
  | coe a => exact ⟨reciprocalChart a, chart_pole a⟩

private theorem away_finite {t : OnePoint K} {g : GL (Fin 2) K} (hg : g • t = ∞)
    (x : {p : OnePoint K // p ≠ t}) : ((coord (g • x.val) : K) : OnePoint K) = g • x.val := by
  cases he : g • x.val with
  | infty => exact (x.property (MulAction.injective g (he.trans hg.symm))).elim
  | coe a => rfl

/-- The punctured line has affine coordinates in every chart with the given pole. -/
noncomputable def punctureChart {t : OnePoint K} (g : GL (Fin 2) K) (hg : g • t = ∞) :
    {p : OnePoint K // p ≠ t} ≃ K := by
  apply Equiv.ofBijective (fun x ↦ coord (g • x.val))
  constructor
  · intro x y h
    apply Subtype.ext
    apply MulAction.injective g
    exact (away_finite hg x).symm.trans ((congrArg OnePoint.some h).trans (away_finite hg y))
  · intro a
    have ht : g⁻¹ • (↑a : OnePoint K) ≠ t := by
      intro h
      have h' := congrArg (fun z : OnePoint K ↦ g • z) h
      rw [smul_inv_smul, hg] at h'
      exact coe_ne_infty a h'
    refine ⟨⟨_,ht⟩, ?_⟩
    simp only [smul_inv_smul]
    rfl

/-- Embed labelled points of the punctured line into the ambient line. -/
def punctureLabel {t : OnePoint K} (e : V ≃ {p : OnePoint K // p ≠ t}) : V ↪ OnePoint K :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

/-- The actual fiber of the hole construction on labelled puncture points. -/
noncomputable def holeFamily [Fintype V] {t : OnePoint K} (e : V ≃ {p : OnePoint K // p ≠ t}) :
    Finset (Finset V) := by
  classical
  exact univ.filter fun B ↦ centered t (B.map (punctureLabel e))

theorem mem_holeFamily [Fintype V] {t : OnePoint K} (e : V ≃ {p : OnePoint K // p ≠ t})
    (B : Finset V) : B ∈ holeFamily e ↔ centered t (B.map (punctureLabel e)) := by
  classical
  simp [holeFamily]

theorem fiber_is_affine [Fintype V] [CharP K 2] {t : OnePoint K} (e : V ≃ {p : OnePoint K // p ≠ t})
    (g : GL (Fin 2) K) (hg : g • t = ∞) :
    holeFamily e = affineFamily (e.trans (punctureChart g hg)) := by
  classical
  ext B
  rw [mem_holeFamily, mem_affineFamily, centered_in_chart g hg, flat]
  have outside : ∞ ∉ move g (B.map (punctureLabel e)) := by
    rw [← hg, mem_move]
    rintro h
    obtain ⟨x,_,hx⟩ := mem_map.mp h
    exact (e x).property hx
  rw [and_iff_right outside, move, card_map, card_map, sum_map, sum_map]
  rfl

theorem hole_isBlockDesign [Fintype V] [CharP K 2] {t : OnePoint K}
    (e : V ≃ {p : OnePoint K // p ≠ t}) : (holeFamily e).IsBlockDesign 3 4 := by
  obtain ⟨g,hg⟩ := chart_exists t
  rw [fiber_is_affine e g hg]
  exact affine_isBlockDesign _

omit [DecidableEq K] in
theorem finite_squares [Finite K] [CharP K 2] (x : K) : ∃ y, y^2 = x := by
  apply Finite.surjective_of_injective (f := fun y : K ↦ y^2) _ x
  intro a b h
  simpa only [sq_eq_sq_iff_eq_or_eq_neg, CharTwo.neg_eq, or_self] using h

/-- Binary finite fields give an overlarge set on q+1 points. Every four-set
has a unique omitted point, and every punctured fiber is a complete S(3,4,q). -/
theorem projective_partition [Fintype K] [CharP K 2] :
    (∀ B : Finset (OnePoint K), B.card = 4 → ∃! t, centered t B) ∧
    ∀ t : OnePoint K, ∃ e : Fin (Fintype.card K) ≃ {p : OnePoint K // p ≠ t},
      (holeFamily e).IsBlockDesign 3 4 := by
  refine ⟨fun _ hb ↦ unique_hole finite_squares hb, ?_⟩
  intro t
  obtain ⟨g,hg⟩ := chart_exists t
  exact ⟨(Fintype.equivFin K).symm.trans (punctureChart g hg).symm, hole_isBlockDesign _⟩

#print axioms fiber_is_affine
#print axioms hole_isBlockDesign
#print axioms projective_partition
end Erdos722.HoleGeometry
