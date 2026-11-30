import Green55BilinearRankPenalty
import Green55QuadraticChirpMass

/-! # Head and tail blocks for a rank-limited bilinear test -/

open Finset Green55SplitPhaseCharacters Green55SplitPhaseCorrelation Green55BilinearRankPenalty
  Green55QuadraticChirpMass
open scoped ComplexConjugate

namespace Green55RankTruncationBlocks

variable {p : ℕ} [Fact p.Prime]

def blocks (p r s : ℕ) : V p (r+s) ≃ₗ[ZMod p] (V p r × V p s) :=
  (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) finSumFinEquiv).trans
    (LinearEquiv.sumPiEquivProdPi (ZMod p) (Fin r) (Fin s) (fun _ => ZMod p))

def head (r s : ℕ) : V p (r+s) →ₗ[ZMod p] V p r :=
  (LinearMap.fst _ _ _).comp (blocks p r s).toLinearMap

def tail (r s : ℕ) : V p (r+s) →ₗ[ZMod p] V p s :=
  (LinearMap.snd _ _ _).comp (blocks p r s).toLinearMap

theorem split_dot (r s : ℕ) (u v : V p (r+s)) :
    dotProduct u v = dotProduct (head r s u) (head r s v) + dotProduct (tail r s u) (tail r s v) :=
  Fin.sum_univ_add _

noncomputable def rows (r s : ℕ) : V p r →ₗ[ZMod p] (Space p (r+s) →ₗ[ZMod p] ZMod p) :=
  LinearMap.mk₂ (ZMod p) (fun u y => dotProduct u (head r s y.2))
    (fun _ _ _ => add_dotProduct ..) (fun _ _ _ => smul_dotProduct ..)
    (fun _ _ _ => by simp [dotProduct_add]) (fun _ _ _ => by simp [dotProduct_smul])

noncomputable def truncation (r s : ℕ) : Form p (r+s) :=
  (rows r s).comp ((head r s).comp (LinearMap.fst _ _ _))

theorem rank_le (r s : ℕ) :
    Module.finrank (ZMod p) (truncation (p := p) r s).range ≤ r := by
  have h := Submodule.finrank_mono (LinearMap.range_comp_le_range
    ((head (p := p) r s).comp (LinearMap.fst (ZMod p) (V p (r+s)) (V p (r+s)))) (rows r s))
  exact h.trans ((rows (p := p) r s).finrank_range_le.trans_eq (by simp [V]))

theorem residual (h₂ : (2 : ZMod p) ≠ 0) (r s : ℕ) (x y : Space p (r+s)) :
    phase x y * conj (chirp (tail r s x.1) * chirp (tail r s y.2) *
      ZMod.stdAddChar (truncation r s x y)) =
      conj (chirp (tail r s x.1 - tail r s y.2)) := by
  let u := tail r s x.1
  let v := tail r s y.2
  have hsub : quadratic (u-v) = quadratic u + quadratic v - dotProduct u v := by
    rw [sub_eq_add_neg,polar h₂]
    simp [quadratic,dotProduct_neg,neg_dotProduct]
    ring
  change ZMod.stdAddChar (dotProduct x.1 y.2) * conj (ZMod.stdAddChar (quadratic u) *
    ZMod.stdAddChar (quadratic v) * ZMod.stdAddChar (dotProduct (head r s x.1) (head r s y.2))) =
    conj (ZMod.stdAddChar (quadratic (u-v)))
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul,← AddChar.map_neg_eq_conj,hsub,split_dot r s]
  congr 1
  dsimp [u,v]
  abel

end Green55RankTruncationBlocks

#print axioms Green55RankTruncationBlocks.split_dot
#print axioms Green55RankTruncationBlocks.rank_le
#print axioms Green55RankTruncationBlocks.residual
