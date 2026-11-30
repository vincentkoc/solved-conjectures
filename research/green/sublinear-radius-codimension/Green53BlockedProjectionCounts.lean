import Green53QuotientRelationCoordinates

/-! # Counting coordinate systems for a blocked projection -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold Green53CriticalPairCodimension
  Green53GrowingRadiusCodimension Green53SectionMaskCodimension
namespace Green53SyndromeRelationSampling
open scoped Classical
local notation "F" => ZMod 2

theorem frame_count (d : ℕ) : Fintype.card (Frame d)≤2^(d*d) := by
  simpa [Fintype.card_pi,ZMod.card,←pow_mul] using Fintype.card_le_of_injective _ (sample_injective d)

theorem blocked_projection {n d s t a : ℕ} (hs : 1≤ s) (pos : 0<t) (rate : d-s≤a*t)
    (Q : Cube n→ₗ[F] Cube d) (onto : Function.Surjective Q) :
    mass (fun g : Frame n => ∃ w,w∉(s-1) • column_alphabet Q g)≤
      (4*2^(d*d))*(ball_fraction s (2*t))^(n-(2^a+1)*t) := by
  classical
  let P (g : Frame n) := ∃ w,w∉(s-1) • column_alphabet Q g
  by_cases sd : s≤d
  · let B := section_coordinates sd
    let trial (e : Frame d) := frame_relations (2*t) Q (B.trans e)
    have sub := mass_cover univ P trial (by
      intro g hg
      obtain ⟨_,E,good⟩ := blocked_relations hs Q onto g hg
      refine ⟨B.symm.trans E,mem_univ _,?_⟩
      have same : B.trans (B.symm.trans E)=E := by ext x; simp
      change frame_relations (2*t) Q (B.trans (B.symm.trans E)) g
      rw [same]; exact good _)
    have one (e : Frame d) (_ : e∈univ) := frame_relation_bound pos rate Q onto (B.trans e)
    apply (sub.trans (sum_le_sum one)).trans
    simp only [sum_const,card_univ,nsmul_eq_mul]
    have pow : 0≤(ball_fraction s (2*t))^(n-(2^a+1)*t) := pow_nonneg (mass_nonneg _) _
    have card : (Fintype.card (Frame d):ℝ)≤2^(d*d) := by exact_mod_cast frame_count d
    nlinarith only [mul_le_mul_of_nonneg_right card pow]
  · have z : mass P=0 := by
      rw [mass_finset P ∅ (by
        intro g
        simp only [notMem_empty,false_iff]
        exact fun h => sd (blocked_relations hs Q onto g h).1)]
      simp
    change mass P≤_
    rw [z]
    exact mul_nonneg (by positivity) (pow_nonneg (mass_nonneg _) _)

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.frame_count
#print axioms Green53SyndromeRelationSampling.blocked_projection
