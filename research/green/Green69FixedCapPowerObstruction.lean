import Green69LayeredOrchardWitness

/-! A fixed cap of three rules out every polynomial dependence on the rich-pair density. -/
namespace Green69FixedCapPowerObstruction
open Finset Green69LayeredOrchardWitness

theorem dyadic (r : ℕ) (hr : 5 ≤ r) : ∃ A : Finset (ℝ × ℝ),
    2^(r*(r-5)) ≤ A.card ∧ A.card ≤ 2^(r*(r+1)) ∧ Green69.AtMostOnLine 3 A ∧
    A.card^2 ≤ 2^(12*r)*Green69.numPairsWithThird A ∧
    ∀ S ⊆ A, Green69.OnCubic S → S.card ≤ 2^(8*r) := by
  let m : ℕ := 2^r
  have hm : 3 ≤ m := (by decide : 3 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) hr)
  obtain ⟨A,sz,lines,rich,cub⟩ := witness m r hm
  have mpos : 0 < m^2 := by positivity
  have q : r*m^2+1 ≤ 2^(3*r) := calc
    _ ≤ (r+1)*m^2 := by nlinarith
    _ ≤ 2^r*m^2 := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=r))
    _ = _ := by dsimp [m];rw [← pow_mul,← pow_add];congr 1;omega
  have mass : 2^(2*r*r) ≤ 2^(10*r)*Green69.numPairsWithThird A := calc
    2^(2*r*r) = (m^2)^r := by dsimp [m];rw [← pow_mul,← pow_mul];congr 1;ring
    _ ≤ (2*((m^2+1)/2))^r := Nat.pow_le_pow_left (by omega) _
    _ = 2^r*(((m^2+1)/2)^r) := mul_pow _ _ _
    _ ≤ 2^r*((2^(3*r))^3*Green69.numPairsWithThird A) := Nat.mul_le_mul_left _
      (rich.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left q 3)))
    _ = _ := by rw [← mul_assoc,← pow_mul,← pow_add];congr 2;omega
  have upper : A.card ≤ 2^(r*(r+1)) := by simpa only [m,pow_mul] using sz
  have squares : (2^(r*(r-5)))^2 ≤ A.card^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=2^(10*r)) _ (by positivity)
    calc 2^(10*r)*(2^(r*(r-5)))^2 = 2^(2*r*r) := by
           rw [← pow_mul,← pow_add]
           congr 1
           have h := congrArg (fun v : ℕ => r*v) (Nat.sub_add_cancel hr)
           nlinarith
         _ ≤ _ := mass.trans (Nat.mul_le_mul_left _ (pairs_le_square A))
  have lower : 2^(r*(r-5)) ≤ A.card := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp squares
  refine ⟨A,lower,upper,lines,?_,?_⟩
  · calc A.card^2 ≤ (2^(r*(r+1)))^2 := Nat.pow_le_pow_left upper _
         _ = 2^(2*r)*2^(2*r*r) := by rw [← pow_mul,← pow_add];congr 1;ring
         _ ≤ 2^(2*r)*(2^(10*r)*Green69.numPairsWithThird A) := Nat.mul_le_mul_left _ mass
         _ = _ := by rw [← mul_assoc,← pow_add];congr 2;omega
  · intro S sub h
    have H := cub S sub h
    simpa only [m,←pow_mul,Nat.mul_comm r 8] using H

theorem no_uniform_power (e : ℕ) (a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ A : Finset (ℝ × ℝ), N ≤ A.card ∧
      Green69.AtMostOnLine 3 A ∧ δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A ∧
      ∀ S ⊆ A, Green69.OnCubic S → (S.card:ℝ) < a*δ^e*A.card := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1/a)
  let r := 15+12*e+b+N
  have hr : 5 ≤ r := by dsimp [r];omega
  obtain ⟨A,lower,_,lines,density,cub⟩ := dyadic r hr
  let K : ℕ := 2^(12*r)
  have Kpos : (0:ℝ)<K := by dsimp [K];positivity
  have dr : (A.card:ℝ)^2 ≤ (K:ℝ)*(Green69.numPairsWithThird A:ℝ) := by exact_mod_cast density
  have NN : N ≤ A.card := by
    apply le_trans _ lower
    have hn : N ≤ r := by dsimp [r];omega
    have hpos : 0 < r-5 := by dsimp [r];omega
    exact (hn.trans (Nat.le_mul_of_pos_right _ hpos)).trans (Nat.lt_two_pow_self (n:=r*(r-5))).le
  have exp : 8*r+12*r*e+b < r*(r-5) := by
    have h : r-5=10+12*e+b+N := by dsimp [r];omega
    rw [h]
    have rb : b ≤ r := by dsimp [r];omega
    nlinarith
  have bound : 2^b*K^e*2^(8*r) < A.card := by
    apply lt_of_lt_of_le _ lower
    dsimp [K]
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have mulA : 1 < a*(2:ℝ)^b := by
    have h := (div_lt_iff₀ ha).mp hb
    have bb : (b:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast (Nat.lt_two_pow_self (n:=b)).le
    nlinarith [mul_le_mul_of_nonneg_left bb ha.le]
  have Kone : (1:ℝ) ≤ K := by exact_mod_cast Nat.one_le_pow (12*r) 2 (by decide)
  refine ⟨1/(K:ℝ),by positivity,(div_le_iff₀ Kpos).mpr (by simpa using Kone),A,NN,lines,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ Kpos]
    linarith
  · intro S sub h
    have sc := cub S sub h
    have u : (2:ℝ)^b*(K:ℝ)^e*S.card < A.card := by
      exact_mod_cast (Nat.mul_le_mul_left (2^b*K^e) sc).trans_lt bound
    have kp : (0:ℝ)<(K:ℝ)^e := by positivity
    have t := mul_lt_mul_of_pos_left u ha
    have w := mul_le_mul_of_nonneg_right mulA.le (show (0:ℝ)≤(K:ℝ)^e*S.card by positivity)
    rw [one_div_pow,mul_one_div,div_mul_eq_mul_div,lt_div_iff₀ kp]
    nlinarith

theorem no_real_power (e a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ A : Finset (ℝ × ℝ), N ≤ A.card ∧
      Green69.AtMostOnLine 3 A ∧ δ*(A.card:ℝ)^2 ≤ Green69.numPairsWithThird A ∧
      ∀ S ⊆ A, Green69.OnCubic S → (S.card:ℝ) < a*δ^e*A.card := by
  obtain ⟨δ,hδ,d1,A,large,cap,rich,small⟩ := no_uniform_power ⌈e⌉₊ a ha N
  refine ⟨δ,hδ,d1,A,large,cap,rich,?_⟩
  intro S sub cub
  have exp := Real.rpow_le_rpow_of_exponent_ge hδ d1 (Nat.le_ceil e)
  rw [Real.rpow_natCast] at exp
  exact (small S sub cub).trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left exp ha.le) (by positivity))

#print axioms Green69FixedCapPowerObstruction.dyadic
#print axioms Green69FixedCapPowerObstruction.no_uniform_power
#print axioms Green69FixedCapPowerObstruction.no_real_power
end Green69FixedCapPowerObstruction
