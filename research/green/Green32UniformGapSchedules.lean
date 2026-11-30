import Green32LogMenuScale
import Green32PolynomialGapCosts

/-! # Uniform bounds at a fixed multiple of the logarithmic gap length -/

namespace Green32UniformGapSchedules

open Finset Real Green32LogMenuScale Green32PolynomialGapCosts Green32DilateMaxGapCertificate
open scoped Classical

theorem square_bracket (p : ℕ) (pos : 0<p.sqrt) : p.sqrt^2≤p ∧ p≤4*p.sqrt^2 := by
  have a := Nat.lt_succ_sqrt' p
  have b := Nat.pow_le_pow_left (show p.sqrt+1≤2*p.sqrt by omega) 2
  exact ⟨Nat.sqrt_le' p,by nlinarith only [a,b]⟩

theorem low (I : Finset (ZMod p)) [Fact p.Prime] (nz : ∀ d∈I,d≠0) (present : I.Nonempty)
    {c : ℝ} (cp : 0<c) (c1 : c≤1) (kp : 4≤p.sqrt) (big : 20*(blocks p I.card)^4≤p.sqrt)
    (twice : (blocks p I.card:ℝ)≤2*logMass p I.card) (xlarge : 1≤c*logMass p I.card) :
    1 ≤ chance I (window c p I.card) p.sqrt * cost c (logMass p I.card) := by
  let k := p.sqrt
  let x := logMass p I.card
  let J := blocks p I.card
  let L := window c p I.card
  have kn : 0<p.sqrt := by omega
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kn
  have pos : 0<x := by change 1≤c*x at xlarge;by_contra! h;nlinarith only [xlarge,mul_nonpos_of_nonneg_of_nonpos cp.le h]
  have jr : x≤(J:ℝ) := Nat.le_ceil _
  obtain ⟨sq,lim⟩ := square_bracket p kn
  have ps : (k:ℝ)^2≤p := by exact_mod_cast sq
  have hi : (p:ℝ)≤4*(k:ℝ)^2 := by exact_mod_cast lim
  have pp : 0<(p:ℝ) := (sq_pos_of_pos kr).trans_le ps
  have ratio : 1≤(p:ℝ)/k := by
    apply (le_div_iff₀ kr).mpr
    have t : (4:ℝ)≤k := by exact_mod_cast kp
    nlinarith only [ps,mul_le_mul_of_nonneg_right t kr.le]
  have raw : (L:ℝ) ≤ c*((p:ℝ)/k)*x := Nat.floor_le (by positivity)
  have lp : 0<L := Nat.floor_pos.mpr (by
    change 1≤c*((p:ℝ)/k)*x;change 1≤c*x at xlarge
    nlinarith only [xlarge,mul_le_mul_of_nonneg_left ratio (mul_nonneg cp.le pos.le)])
  have width : L≤4*k*J := by
    have lim' : (p:ℝ)/k ≤ 4*k := (div_le_iff₀ kr).mpr (by nlinarith only [hi])
    have u : c*((p:ℝ)/k) ≤ 4*k := by
      exact (mul_le_mul_of_nonneg_right c1 (by positivity)).trans (by simpa using lim')
    have rr : (L:ℝ)≤4*k*J := raw.trans (mul_le_mul u jr pos.le (by positivity))
    exact_mod_cast rr
  have scaled : (L:ℝ)*k/p ≤ c*x := by
    apply (div_le_iff₀ pp).mpr
    calc _ ≤ c*((p:ℝ)/k)*x*k := mul_le_mul_of_nonneg_right raw kr.le
         _ = _ := by field_simp
  have mass : exp x = (k:ℝ)*I.card := exp_log (mul_pos kr (Nat.cast_pos.mpr (card_pos.mpr present)))
  exact Green32PolynomialGapCosts.lower I nz present pos jr twice mass big sq lp width scaled

theorem high (I : Finset (ZMod p)) [Fact p.Prime] (nz : ∀ d∈I,d≠0) (present : I.Nonempty)
    {c : ℝ} (cp : 1<c) (kp : 4≤p.sqrt) (big : 20*(blocks p I.card)^4≤p.sqrt)
    (cx : c≤logMass p I.card) :
    chance I (window c p I.card) p.sqrt ≤ 6*exp 2*exp (-(c-1)*logMass p I.card) := by
  let k := p.sqrt
  let x := logMass p I.card
  let N := window c p I.card
  let J := blocks p I.card
  have kn : 0<p.sqrt := by omega
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kn
  have k4 : (4:ℝ)≤k := by exact_mod_cast kp
  obtain ⟨sq,lim⟩ := square_bracket p kn
  have ps : (k:ℝ)^2≤p := by exact_mod_cast sq
  have pp : 0<(p:ℝ) := (sq_pos_of_pos kr).trans_le ps
  have xp : 1<x := cp.trans_le cx
  have jr : x≤(J:ℝ) := Nat.le_ceil _
  have raw : (N:ℝ) ≤ c*((p:ℝ)/k)*x := Nat.floor_le (by positivity)
  have next : c*((p:ℝ)/k)*x < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have kraw : (k:ℝ) ≤ c*((p:ℝ)/k)*x := by
    have div : (k:ℝ) ≤ (p:ℝ)/k := (le_div_iff₀ kr).mpr (by nlinarith only [ps])
    calc
      (k:ℝ) = 1*k*1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul cp.le div kr.le (by linarith)) xp.le (by norm_num) (by positivity)
  have fits : k≤N := Nat.le_floor kraw
  have jjp : 1≤J := by exact_mod_cast (show (1:ℝ)≤J by linarith)
  have rbig : 20*(J:ℝ)^4 ≤ k := by exact_mod_cast big
  have sqJ : (J:ℝ)^2 ≤ (J:ℝ)^4 := by exact_mod_cast Nat.pow_le_pow_right jjp (by decide : 2≤4)
  have cxsmall : c*x<k := by
    have up := mul_le_mul (cx.trans jr) jr (by linarith : 0≤x) (by positivity : (0:ℝ)≤J)
    nlinarith only [up,rbig,sqJ,kr]
  have room : N<p := by
    have rr : c*((p:ℝ)/k)*x < p := by
      calc _ = (c*x)*((p:ℝ)/k) := by ring
           _ < k*((p:ℝ)/k) := mul_lt_mul_of_pos_right cxsmall (div_pos pp kr)
           _ = _ := by field_simp
    exact_mod_cast raw.trans_lt rr
  have lower : c*x-2 ≤ ((N-k:ℕ):ℝ)*k/p := by
    rw [Nat.cast_sub fits,le_div_iff₀ pp]
    have nn := mul_lt_mul_of_pos_right next kr
    have eq : c*((p:ℝ)/k)*x*k=c*x*p := by field_simp
    rw [eq] at nn
    nlinarith only [nn,ps,mul_le_mul_of_nonneg_right k4 kr.le]
  have nn := Green32ArcEntranceCounting.upper I nz (K := k) kn
    (by simpa [Nat.sub_add_cancel fits] using room : (N-k)+k<p)
  rw [Nat.sub_add_cancel fits] at nn
  have upper : p/k≤4*k := Nat.div_le_of_le_mul (by nlinarith only [lim])
  have rt : ((p/k+2:ℕ):ℝ) ≤ 6*k := by exact_mod_cast (by omega : p/k+2≤6*k)
  have mass : exp x = (k:ℝ)*I.card := exp_log (mul_pos kr (Nat.cast_pos.mpr (card_pos.mpr present)))
  apply nn.trans
  calc
    _ ≤ ((I.card:ℝ)*(6*k))*exp (2-c*x) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left rt (by positivity)) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
      linarith only [lower]
    _ = _ := by
      rw [show (I.card:ℝ)*(6*k)=6*exp x by rw [mass];ring]
      rw [mul_assoc,←exp_add,mul_assoc,←exp_add];congr 2;ring

end Green32UniformGapSchedules

#print axioms Green32UniformGapSchedules.low
#print axioms Green32UniformGapSchedules.high
