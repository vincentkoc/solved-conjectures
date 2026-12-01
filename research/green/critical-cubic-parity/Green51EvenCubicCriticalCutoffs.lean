import Green51CriticalCubicCoverRate
import Green51CubicCriticalOffsets

/-! # explicit probability bounds at the last two critical row counts -/

open scoped Pointwise

open Finset Green51FibreBalance Green51EvenRelationCovers

open scoped Classical

namespace Green51CriticalCubicParity

theorem proportional_bound {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K]
    [Fintype K] {m : ℕ} (hm : 2 ≤ m) (dim : Module.finrank F K=m) (ev : Even m)
    (z : I → K) (e : ℕ) (hn : 2 ≤ Fintype.card I) (nq : Fintype.card I ≤ Fintype.card K)
    (u : ℝ) (hu : 0 ≤ u) (uu : u ≤ 1/2)
    (scale : (2:ℝ)^(Fintype.card I-1)=u*(Fintype.card K:ℝ)^2) :
    u-u^2/2-4/(Fintype.card K:ℝ) ≤ coverProbability z e := by
  classical
  let n := Fintype.card I
  let q := Fintype.card K
  let A := Fintype.card (Kˣ×K)
  let L := 2^(n-1)-n
  have large : n ≤ 2^(n-1) := by
    have two := twice_le_pow (n-1)
    have h : 2 ≤ n := hn
    omega
  have hL : (L:ℝ)=u*(q:ℝ)^2-n := by
    dsimp only [L]
    rw [Nat.cast_sub large,Nat.cast_pow,Nat.cast_ofNat]
    rw [←scale]
  have aq : A=q*(q-1) := by simp [A,q,Fintype.card_prod,Fintype.card_units,Nat.mul_comm]
  have rate := finite_shift q n L A u Fintype.one_lt_card nq aq hL hu uu
  exact rate.trans (even_rate hm dim ev z e hn)

theorem even_cutoffs {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    {m : ℕ} (hm : 2 ≤ m) (dim : Module.finrank F K=m) (ev : Even m)
    (z : Fin (2*m-1) → K) (z' : Fin (2*m) → K) (e : ℕ) :
    7/32-4/(Fintype.card K:ℝ) ≤ coverProbability z e ∧
    3/8-4/(Fintype.card K:ℝ) ≤ coverProbability z' e := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have nle := twice_le_pow m
  have square : ((2:ℝ)^m)^2=2^(2*m) := by rw [←pow_mul,Nat.mul_comm]
  have S₁ : (2:ℝ)^(2*m-1-1)*4=2^(2*m) := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_add]
    congr 1
    omega
  have S₂ : (2:ℝ)^(2*m-1)*2=2^(2*m) := by
    rw [←pow_succ]
    congr 1
    omega
  constructor
  · have h := proportional_bound hm dim ev z e (by simp;omega)
        (by simpa only [Fintype.card_fin,card] using (Nat.sub_le (2*m) 1).trans nle)
        (1/4) (by norm_num) (by norm_num) (by simp only [Fintype.card_fin,card,Nat.cast_pow,Nat.cast_ofNat,square];linarith only [S₁])
    norm_num at h
    linarith only [h]
  · have h := proportional_bound hm dim ev z' e (by simp;omega)
        (by simpa only [Fintype.card_fin,card] using nle)
        (1/2) (by norm_num) (by norm_num) (by simp only [Fintype.card_fin,card,Nat.cast_pow,Nat.cast_ofNat,square];linarith only [S₂])
    norm_num at h
    linarith only [h]

end Green51CriticalCubicParity

#print axioms Green51CriticalCubicParity.proportional_bound
#print axioms Green51CriticalCubicParity.even_cutoffs
