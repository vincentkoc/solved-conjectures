import Green53TailConstrainedArrays
import Green53InternalFrameMasks

/-! # The short-dependency test for the projected columns of a frame -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold Green53CriticalPairCodimension
  Green53GrowingRadiusCodimension Green53SectionMaskCodimension
namespace Green53SyndromeRelationSampling
open scoped Classical
local notation "F" => ZMod 2

def frame_relations {n d s l : ℕ} (m : ℕ) (Q : Cube n→ₗ[F] Cube d)
    (E : (Cube s×Cube l)≃ₗ[F] Cube d) (g : Frame n) : Prop :=
  let z := fun j => E.symm (Q (column g j))
  relation_test m (fun j => (z j).2) (fun j => (z j).1)

theorem blocked_relations {n d s : ℕ} (hs : 1≤ s) (Q : Cube n→ₗ[F] Cube d)
    (onto : Function.Surjective Q) (g : Frame n) (miss : ∃ w,w∉(s-1) • column_alphabet Q g) :
    s≤d ∧ ∃ E : (Cube s×Cube (d-s))≃ₗ[F] Cube d,∀ m,frame_relations m Q E g := by
  classical
  let A := column_alphabet Q g
  obtain ⟨w,no⟩ := miss
  have len : s-1+1=s := Nat.sub_add_cancel hs
  obtain ⟨v,short⟩ : ∃ v : Fin s→Cube d,shortest_word A v :=
    Eq.mp (congrArg (fun j : ℕ => ∃ v : Fin j→Cube d,shortest_word A v) len)
      (exact_length A (mem_insert_self ..) (alphabet_span Q onto g) no)
  obtain ⟨sd,E,coords⟩ := shortest_coordinates short
  refine ⟨sd,E,?_⟩
  intro m U small zero
  apply le_trans _ small
  apply relation_norm short E coords _ _ _ U zero
  intro j
  change E (E.symm (Q (column g j)))∈A
  rw [E.apply_symm_apply]
  exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩)

theorem frame_relation_bound {n d s l t a : ℕ} (pos : 0<t) (rate : l≤a*t)
    (Q : Cube n→ₗ[F] Cube d) (onto : Function.Surjective Q) (E : (Cube s×Cube l)≃ₗ[F] Cube d) :
    mass (frame_relations (2*t) Q E)≤4*(ball_fraction s (2*t))^(n-(2^a+1)*t) := by
  let L := E.symm.toLinearMap.comp Q
  let P (z : Fin n→Cube s×Cube l) := relation_test (2*t) (fun j => (z j).2) (fun j => (z j).1)
  have size : (Fintype.card (Fin n→Cube n):ℝ)≤4*Fintype.card (Frame n) := by
    simpa [Fintype.card_pi,ZMod.card] using frame_sample_floor n
  have comp := sample_restriction (fun g : Frame n => column g) (sample_injective n)
    (frame_relations (2*t) Q E) (fun x => P (fun j => L (x j))) (fun _ h => h) 4 size
  rw [word_pull L (E.symm.surjective.comp onto) _ P] at comp
  exact comp.trans (mul_le_mul_of_nonneg_left (split_array_bound pos rate) (by positivity))

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.frame_relations
#print axioms Green53SyndromeRelationSampling.blocked_relations
#print axioms Green53SyndromeRelationSampling.frame_relation_bound
