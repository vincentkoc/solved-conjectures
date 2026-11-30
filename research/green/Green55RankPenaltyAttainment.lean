import Green55RankTruncationBlocks

/-! # Sharpness of the bilinear rank penalty across all coordinate splits -/

open Finset Green55SplitPhaseCharacters Green55SplitPhaseCorrelation Green55BilinearRankPenalty
  Green55QuadraticChirpMass Green55RankTruncationBlocks
open scoped ComplexConjugate

namespace Green55RankPenaltyAttainment

variable {p : ℕ} [Fact p.Prime]

theorem tail_sum (r s : ℕ) (f : V p s → ℂ) :
    (∑ u : V p (r+s), f (tail r s u)) = (Fintype.card (V p r) : ℂ) * ∑ z, f z := by
  have h := (blocks p r s).toEquiv.sum_comp (fun q => f q.2)
  simpa [tail,Fintype.sum_prod_type] using h

theorem differences {m : ℕ} (f : V p m → ℂ) :
    (∑ x : Space p m, ∑ y : Space p m, f (x.1-y.2)) =
      (Fintype.card (V p m) : ℂ)^3 * ∑ z, f z := by
  have h (u : V p m) : (∑ t, f (u-t)) = ∑ z, f z := (Equiv.subLeft u).sum_comp f
  simp only [Fintype.sum_prod_type,h,sum_const,card_univ,nsmul_eq_mul]
  simp only [Space,Fintype.card_prod,Nat.cast_mul]
  ring

theorem sharp (h₂ : (2 : ZMod p) ≠ 0) (r s : ℕ) :
    ∃ (T : Form p (r+s)) (a b c : Space p (r+s) → ℂ),
      Module.finrank (ZMod p) T.range ≤ r ∧ (∀ x, ‖a x‖ = 1) ∧
      (∀ x, ‖b x‖ = 1) ∧ (∀ x, ‖c x‖ = 1) ∧
      (Fintype.card (V p (r+s)) : ℝ) * ‖correlation T a b c‖^2 = (p:ℝ)^r := by
  classical
  let a (x : Space p (r+s)) := chirp (tail r s x.1)
  let b (y : Space p (r+s)) := chirp (tail r s y.2)
  let c (_ : Space p (r+s)) := (1:ℂ)
  refine ⟨truncation r s,a,b,c,rank_le _ _,fun _ => by simp [a,chirp,AddChar.norm_apply],
    fun _ => by simp [b,chirp,AddChar.norm_apply],fun _ => norm_one,?_⟩
  let f (z : V p s) := conj (chirp z)
  have pt (x y : Space p (r+s)) : phase x y *
      conj (a x * b y * c (x-y) * ZMod.stdAddChar (truncation r s x y)) =
        f (tail r s (x.1-y.2)) := by simpa [a,b,c,f] using residual h₂ r s x y
  unfold correlation
  simp_rw [pt]
  rw [differences (fun u => f (tail r s u)),tail_sum r s f]
  have hf : ‖∑ z, f z‖^2 = Fintype.card (V p s) := by
    simpa [f,← map_sum] using gauss (m := s) h₂
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_natCast,div_pow,mul_pow,hf]
  simp only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_add,Nat.cast_mul,Nat.cast_pow]
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp

end Green55RankPenaltyAttainment

#print axioms Green55RankPenaltyAttainment.tail_sum
#print axioms Green55RankPenaltyAttainment.differences
#print axioms Green55RankPenaltyAttainment.sharp
