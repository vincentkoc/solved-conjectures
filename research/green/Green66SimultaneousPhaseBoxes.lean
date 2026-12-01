import Mathlib

/-! The simultaneous Dirichlet pigeonhole bound with a prescribed multiple in the denominator. -/

namespace Green66SimultaneousPhaseBoxes
open Finset
noncomputable section

def bucket {L : ℕ} (l : 0<L) (x : ℝ) : Fin L :=
  ⟨⌊Int.fract x*L⌋.toNat, by
    have pos : (0:ℝ)<L := by exact_mod_cast l
    apply (Int.toNat_lt (Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) pos.le))).mpr
    apply Int.floor_lt.mpr
    simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one x) pos⟩

theorem near {L : ℕ} (l : 0<L) {x y : ℝ} (h : bucket l x=bucket l y) :
    |(x-y)-((⌊x⌋-⌊y⌋:ℤ):ℝ)| < 1/L := by
  have pos : (0:ℝ)<L := by exact_mod_cast l
  have nonneg (t : ℝ) : 0 ≤ ⌊Int.fract t*L⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) pos.le)
  have ids := congrArg (fun i : Fin L => (i.val:ℤ)) h
  change (⌊Int.fract x*L⌋.toNat:ℤ)=(⌊Int.fract y*L⌋.toNat:ℤ) at ids
  rw [Int.toNat_of_nonneg (nonneg x),Int.toNat_of_nonneg (nonneg y)] at ids
  have close := Int.abs_sub_lt_one_of_floor_eq_floor ids
  apply (lt_div_iff₀ pos).mpr
  rw [← abs_of_pos pos, ← abs_mul]
  convert close using 2
  simp only [Int.fract,Int.cast_sub]
  ring

theorem simultaneous {K L : ℕ} (l : 0<L) (x : Fin K → ℝ) :
    ∃ q : ℕ, 0<q ∧ q≤L^K ∧ ∀ i, ∃ z : ℤ, |(q:ℝ)*x i-z| < 1/L := by
  let f (a : Fin (L^K+1)) (i : Fin K) := bucket l ((a.val:ℝ)*x i)
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have witness (a b : Fin (L^K+1)) (ab : a<b) (same : f a=f b) :
      ∃ q : ℕ, 0<q ∧ q≤L^K ∧ ∀ i, ∃ z : ℤ, |(q:ℝ)*x i-z| < 1/L := by
    have ord : a.val < b.val := ab
    refine ⟨b.val-a.val,Nat.sub_pos_of_lt ord,by have := b.isLt; omega,?_⟩
    intro i
    have h := near l (congrFun same.symm i)
    refine ⟨⌊(b.val:ℝ)*x i⌋-⌊(a.val:ℝ)*x i⌋,?_⟩
    rw [Nat.cast_sub ord.le,sub_mul]
    exact h
  rcases lt_or_gt_of_ne ne with h|h
  · exact witness a b h eq
  · exact witness b a h eq.symm

theorem multiple {K L : ℕ} (l : 0<L) (M : ℕ) (x : Fin K → ℝ) :
    ∃ q : ℕ, 0<q ∧ q≤L^K ∧ ∀ i, ∃ z : ℤ, |((M*q:ℕ):ℝ)*x i-z| < 1/L := by
  obtain ⟨q,qp,cap,h⟩ := simultaneous l (fun i => M*x i)
  refine ⟨q,qp,cap,fun i => ?_⟩
  obtain ⟨z,hz⟩ := h i
  exact ⟨z,by simpa only [Nat.cast_mul,mul_left_comm,mul_assoc] using hz⟩

#print axioms Green66SimultaneousPhaseBoxes.bucket
#print axioms Green66SimultaneousPhaseBoxes.near
#print axioms Green66SimultaneousPhaseBoxes.simultaneous
#print axioms Green66SimultaneousPhaseBoxes.multiple

end
end Green66SimultaneousPhaseBoxes
