import Green55PhaseRowMenu

/-! # The rank penalty for a one-bounded Green 55 test -/

open Finset Green55SplitPhaseCharacters Green55SplitPhaseCorrelation Green55PhaseRowMenu
open scoped Classical ComplexConjugate

namespace Green55BilinearRankPenalty

variable {p m : ℕ} [Fact p.Prime]

abbrev Form (p m : ℕ) := Space p m →ₗ[ZMod p] Space p m →ₗ[ZMod p] ZMod p

noncomputable def correlation (T : Form p m) (a b c : Space p m → ℂ) : ℂ :=
  (∑ x, ∑ y, phase x y * conj (a x * b y * c (x-y) * ZMod.stdAddChar (T x y))) /
    (Fintype.card (V p m) : ℂ)^4

theorem bounded_mass (a : Space p m → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) :
    mass a ≤ (Fintype.card (V p m) : ℝ)^2 := by
  calc
    _ ≤ ∑ _x : Space p m, (1:ℝ)^2 :=
      sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (ha x) _
    _ = _ := by simp [Space,pow_two]

/-- For this unit-modulus input, the square of any three-factor correlation
times the half-space cardinality is bounded by the size of the image of the
bilinear test map. -/
theorem rank_penalty (T : Form p m) (a b c : Space p m → ℂ)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1) (hc : ∀ x, ‖c x‖ ≤ 1) :
    (Fintype.card (V p m) : ℝ) * ‖correlation T a b c‖^2 ≤ (p:ℝ)^(Module.finrank (ZMod p) T.range) := by
  classical
  let A (x : Space p m) := conj (a x)
  let B (i : T.range) (y : Space p m) := conj (b y * ZMod.stdAddChar (i.val y))
  let C (x : Space p m) := conj (c x)
  let d : ℝ := Fintype.card (V p m)
  have hd : 0 < d := by dsimp [d]; positivity
  have eqn : correlation T a b c = corrected T.rangeRestrict B A C /
      (Fintype.card (V p m) : ℂ)^4 := by
    unfold correlation corrected
    congr 1
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp only [A,B,C,map_mul,show ((T.rangeRestrict x).val y) = T x y from rfl]
    ring
  have ma : mass A ≤ d^2 := bounded_mass _ (fun x => by simpa [A] using ha x)
  have mb (i : T.range) : mass (B i) ≤ d^2 :=
    bounded_mass _ (fun y => by simpa [B,AddChar.norm_apply] using hb y)
  have mc : mass C ≤ d^2 := bounded_mass _ (fun x => by simpa [C] using hc x)
  have hmenu : rowSet T.rangeRestrict = univ := by
    ext i
    simp only [rowSet,mem_image,mem_univ,true_and,iff_true]
    exact T.surjective_rangeRestrict i
  have hcard : #(rowSet T.rangeRestrict) = p^(Module.finrank (ZMod p) T.range) := by
    rw [hmenu,card_univ,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  have h := menu_bound T.rangeRestrict B A C (d^2) (fun i _ => mb i)
  rw [hcard,Nat.cast_pow] at h
  have hraw : ‖corrected T.rangeRestrict B A C‖^2 ≤
      (p:ℝ)^(Module.finrank (ZMod p) T.range) * d^7 := by
    apply h.trans
    change _ * (d * mass A * d^2 * mass C) ≤ _
    calc
      _ ≤ (p:ℝ)^_ * (d * d^2 * d^2 * d^2) := by
        have hA : 0 ≤ mass A := by unfold mass; positivity
        have hC : 0 ≤ mass C := by unfold mass; positivity
        gcongr
      _ = _ := by ring
  rw [eqn,norm_div,norm_pow,Complex.norm_natCast,div_pow,← mul_div_assoc]
  change d * _ / (d^4)^2 ≤ _
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ d * ((p:ℝ)^_ * d^7) := mul_le_mul_of_nonneg_left hraw hd.le
    _ = _ := by ring

end Green55BilinearRankPenalty

#print axioms Green55BilinearRankPenalty.bounded_mass
#print axioms Green55BilinearRankPenalty.rank_penalty
