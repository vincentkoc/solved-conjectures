import Green53SectionMaskCounts

/-! # Probability of an incomplete iterated column sum -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
  Green53CriticalPairCodimension Green53GrowingRadiusCodimension
namespace Green53SectionMaskCodimension
open scoped Classical
local notation "F" => ZMod 2

noncomputable def section_coordinates {d s : ℕ} (le : s≤d) : (Cube s×Cube (d-s))≃ₗ[F] Cube d :=
  LinearEquiv.ofFinrankEq _ _ (by
    simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; omega)

theorem incomplete_chance {n d s : ℕ} (hs : 3≤ s) (Q : Cube n→ₗ[F] Cube d) (onto : Function.Surjective Q) :
    mass (fun g : Frame n => ∃ w,w∉(s-1) • column_alphabet Q g) ≤
      (4*2^(d*d+s*(s+1)*2^(d-s)))*(((s:ℝ)+1)/2^s)^n := by
  classical
  let P (g : Frame n) := ∃ w,w∉(s-1) • column_alphabet Q g
  by_cases sd : s≤d
  · let B := section_coordinates sd
    let trial (p : MaskCode d s) (g : Frame n) := ∀ j,Q (column g j)∈decode_mask B p
    have sub := mass_cover univ P trial (by
      intro g h
      obtain ⟨w,miss⟩ := h
      obtain ⟨_,E,t,incl⟩ := coded_alphabet hs _ (mem_insert_self ..) (alphabet_span Q onto g) miss
      obtain ⟨p,hp⟩ := encode_mask B E t
      refine ⟨p,mem_univ _,?_⟩
      intro j
      rw [hp]
      exact incl (mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))
    have one (p : MaskCode d s) (_ : p∈univ) : mass (trial p)≤4*(((s:ℝ)+1)/2^s)^n :=
      (frame_occupancy Q onto _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (decode_size sd B p) n) (by positivity))
    apply (sub.trans (sum_le_sum one)).trans_eq
    simp only [sum_const,card_univ,nsmul_eq_mul,code_card,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · have eqn : mass P=0 := by
      rw [mass_finset P ∅ (by
        intro g
        simp only [notMem_empty,false_iff,P]
        rintro ⟨w,miss⟩
        exact sd (coded_alphabet hs _ (mem_insert_self ..) (alphabet_span Q onto g) miss).1)]
      simp
    change mass P≤_
    rw [eqn]; positivity

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.section_coordinates
#print axioms Green53SectionMaskCodimension.incomplete_chance
