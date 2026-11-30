import Green37PeriodicKakeyaFibres
import FormalConjectures.GreensOpenProblems.«37»

/-! # Finite line witnesses for the canonical Green 37 covering predicate -/

open Finset Green37PeriodicKakeyaFibres

namespace Green37LiteralAPWitness

theorem contains (A : Finset ℕ) (k d : ℕ) (dp : 0 < d) :
    Set.ContainsAP (A : Set ℕ) k d ↔ ∃ s, line s d k ⊆ A := by
  constructor
  · rintro ⟨s,U,sub,_,shape⟩
    refine ⟨s,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    apply sub
    rw [shape]
    exact ⟨j,by exact_mod_cast mem_range.mp hj,by simp [nsmul_eq_mul]⟩
  · rintro ⟨s,h⟩
    refine ⟨s,(line s d k : Set ℕ),h,?_,?_⟩
    · rw [ENat.card_coe_set_eq,Set.encard_coe_eq_coe_finsetCard]
      have inject : Function.Injective (fun j : ℕ => s+j*d) :=
        fun _ _ eq => Nat.eq_of_mul_eq_mul_right dp (Nat.add_left_cancel eq)
      simp only [line,card_image_of_injective _ inject,card_range]
    · ext x
      constructor
      · intro hx
        obtain ⟨j,hj,eq⟩ := mem_image.mp hx
        exact ⟨j,by exact_mod_cast mem_range.mp hj,by simpa [nsmul_eq_mul] using eq⟩
      · rintro ⟨j,hj,rfl⟩
        exact mem_image.mpr ⟨j,mem_range.mpr (by exact_mod_cast hj),by simp [nsmul_eq_mul]⟩

def directions (N : ℕ) := Icc 1 N

def aligned (N k : ℕ) := (directions N).biUnion fun d => line 0 d k

theorem all_lines (A : Finset ℕ) (N k : ℕ) :
    Green37.IsAPCover (A : Set ℕ) N k ↔ ∃ s : ℕ → ℕ, ∀ d∈directions N, line (s d) d k ⊆ A := by
  classical
  constructor
  · intro cover
    have exists_line (d) (hd : d∈directions N) : ∃ s, line s d k ⊆ A :=
      (contains A k d (mem_Icc.mp hd).1).mp (cover d (mem_Icc.mp hd))
    exact ⟨fun d => if h : d∈directions N then (exists_line d h).choose else 0,fun d hd => by
      simpa only [dif_pos hd] using (exists_line d hd).choose_spec⟩
  · rintro ⟨s,h⟩ d hd
    exact (contains A k d hd.1).mpr ⟨s d,h d (mem_Icc.mpr hd)⟩

theorem aligned_cover (N k : ℕ) : Green37.IsAPCover (aligned N k : Set ℕ) N k :=
  (all_lines _ _ _).mpr ⟨fun _ => 0,fun d hd x hx => mem_biUnion.mpr ⟨d,hd,hx⟩⟩

theorem upper (N k : ℕ) : Green37.m N k ≤ (aligned N k).card :=
  Nat.sInf_le ⟨aligned N k,rfl,aligned_cover N k⟩

theorem attained (N k : ℕ) : ∃ A : Finset ℕ, A.card=Green37.m N k ∧
    Green37.IsAPCover (A : Set ℕ) N k := by
  let S := {j | ∃ A : Finset ℕ, A.card=j ∧ Green37.IsAPCover (A : Set ℕ) N k}
  have hi : S.Nonempty := ⟨_,aligned N k,rfl,aligned_cover N k⟩
  exact Nat.sInf_mem hi

#print axioms contains
#print axioms all_lines
#print axioms aligned_cover
#print axioms upper
#print axioms attained

end Green37LiteralAPWitness
