import HosoyaRoughRankSieveScale

/-! Separate the prime-counting sieve's padding from the lower endpoint for rank primes. -/
namespace Arxiv.«2211.10788».RoughMultiples
open Finset NeighborRoughGaps

theorem mass_from {z Y R T : ℕ} (hz : 1<z) (zR : z≤R) (hR : (z^4)^4≤R)
    (RT : R≤T) (n : ℕ) :
    (∑ q∈rankPrimes T (2^n*T),rankMass z Y R q)*(Real.log ((z:ℝ)+1))^2 +
      576*(Y/(2^n*T):ℕ) ≤ 576*(Y/T:ℕ)+288*(n:ℝ)*(R+1) := by
  induction n with
  | zero => simp [rankPrimes]
  | succ n ih =>
    let W := 2^n*T
    have TW : T≤W := Nat.le_mul_of_pos_left T (by positivity)
    have edge : 2^(n+1)*T=2*W := by dsimp [W];rw [pow_succ'];ring
    have parts : rankPrimes T (2*W)=rankPrimes T W ∪ primeBand W := by
      unfold rankPrimes primeBand
      rw [←Ioc_union_Ioc_eq_Ioc TW (show W≤2*W by omega),filter_union]
    have dis : Disjoint (rankPrimes T W) (primeBand W) := by
      exact disjoint_left.mpr fun q h h' =>
        (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h).1).2) (mem_Ioc.mp (mem_filter.mp h').1).1
    have half : 2*(Y/(2*W))≤Y/W := by
      rw [Nat.mul_comm 2 W,←Nat.div_div_eq_div_mul,Nat.mul_comm]
      exact Nat.div_mul_le_self ..
    have realhalf : 2*((Y/(2*W):ℕ):ℝ) ≤ ((Y/W:ℕ):ℝ) := by exact_mod_cast half
    have step := rank_mass_band (Y:=Y) hz zR (RT.trans TW) hR
    change (∑ q∈rankPrimes T W,rankMass z Y R q)*_ + 576*(Y/W:ℕ) ≤ _ at ih
    rw [edge,parts,sum_union dis,add_mul]
    simp only [Nat.cast_succ,Nat.cast_add] at step ⊢
    linarith only [ih,step,realhalf]

def limit (h H : ℕ) := h*(radius (2*h))^2/H

theorem square_radius (h : ℕ) : radius (2*h)=(radius h)^2 := by
  rw [radius_power,radius_power,←pow_mul];congr 1;ring

theorem ranks_scale {h H : ℕ} (hp : 0<H) (width : 8*H≤radius h) :
    let B := radius h
    let T := radius (2*h)
    let Y := limit h H
    H*(Y/T)≤h*T ∧ H*(B+1)≤T/4 ∧ 0<T ∧ B≤T ∧ Y≤2^(16385*h)*T := by
  dsimp only
  let B := radius h
  let T := radius (2*h)
  let Y := limit h H
  have Bp : 0<B := by dsimp [B];rw [radius_power];positivity
  have Tpow : T=B*B := by dsimp [T,B];rw [square_radius,pow_two]
  have Tp : 0<T := by rw [Tpow];positivity
  have BT : B≤T := Tpow ▸ Nat.le_mul_of_pos_right B Bp
  have yf : H*Y≤(h*T)*T := by
    change H*(h*T^2/H)≤_
    rw [pow_two,←Nat.mul_assoc]
    exact Nat.mul_div_le ..
  have bound : H*(Y/T)≤h*T := by
    apply Nat.le_of_mul_le_mul_right _ Tp
    calc H*(Y/T)*T = H*((Y/T)*T) := by ring
         _ ≤ H*Y := Nat.mul_le_mul_left H (Nat.div_mul_le_self ..)
         _ ≤ _ := yf
  have pad : H*(B+1)≤T/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    have w : 8*H≤B := width
    have twice : B+1≤2*B := by omega
    calc H*(B+1)*4 ≤ H*(2*B)*4 := Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left H twice)
         _ = (8*H)*B := by ring
         _ ≤ B*B := Nat.mul_le_mul_right B w
         _ = T := Tpow.symm
  have boundY : Y≤(h*T)*T := (Nat.le_mul_of_pos_left Y hp).trans yf
  have e : 2^(16385*h)=2^h*T := by
    dsimp [T];rw [radius_power,←pow_add];congr 1;ring
  have powh : h≤2^h := Nat.lt_two_pow_self.le
  refine ⟨bound,pad,Tp,BT,boundY.trans (Nat.mul_le_mul_right T ?_)⟩
  rw [e];exact Nat.mul_le_mul_right T powh

#print axioms mass_from
#print axioms ranks_scale
end Arxiv.«2211.10788».RoughMultiples
