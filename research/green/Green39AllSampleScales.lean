import Green39FixedAbelianCover
import Green39TripleEntropy

/-! # A fixed small-expansion cover for every growing sample size -/

open Filter Real Topology Finset Green39FixedAbelianCover Green39IndependentSliceProbability Green39TripleEntropy
open scoped Pointwise Classical

namespace Green39AllSampleScales

theorem fixed_at_scale {a b : ℝ} (one : 1<a) (ab : a<b) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], k≤Fintype.card G →
      ∃ T U : Finset G, ⌈(Fintype.card G:ℝ)/k⌉₊≤U.card ∧
        (T+U).card≤⌊b*((Fintype.card G:ℝ)/k)*log k⌋₊ ∧
        chance (fun A => A+T≠univ) k ≤ exp (-(a-1)*log k) := by
  have ap : 0<a := zero_lt_one.trans one
  have gap := sub_pos.mpr ab
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (polynomial_domination (C:=a) zero_lt_one ap 1),
    top.eventually_ge_atTop (9/(b-a)),top.eventually_ge_atTop (0:ℝ),eventually_ge_atTop (1:ℕ)] with k grow slack lp pos
  intro G _ _ fit
  let N := Fintype.card G
  let s := (N:ℝ)/k
  let L := ⌈a*s*log k⌉₊
  let t := ⌈s⌉₊
  have kk : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have ko : (1:ℝ)≤k := by exact_mod_cast pos
  have nn : (0:ℝ)<N := by exact_mod_cast Fintype.card_pos (α:=G)
  have scale : s*k=(N:ℝ) := div_mul_cancel₀ _ kk.ne'
  have so : (1:ℝ)≤ s := (le_div_iff₀ kk).mpr (by simpa only [one_mul] using (show (k:ℝ)≤N by exact_mod_cast fit))
  have sp := zero_lt_one.trans_le so
  have tl : s≤t := Nat.le_ceil _
  have th : (t:ℝ)<s+1 := Nat.ceil_lt_add_one sp.le
  have tp : 0<t := Nat.ceil_pos.mpr sp
  have ts : t≤N := by
    apply Nat.ceil_le.mpr
    calc
      s = s*1 := (mul_one _).symm
      _ ≤ s*k := mul_le_mul_of_nonneg_left ko sp.le
      _ = _ := scale
  have slow : a*log k ≤ (k:ℝ) := by simpa only [pow_one,one_mul,exp_log kk] using grow
  have ls : L≤N := by
    apply Nat.ceil_le.mpr
    nlinarith only [scale,mul_le_mul_of_nonneg_left slow sp.le]
  have ll : a*s*log k≤L := Nat.le_ceil _
  have lh : (L:ℝ)<a*s*log k+1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨T,U,ku,sz,pr⟩ := fixed_pair (G:=G) tp ts ls fit
  have room := (div_le_iff₀ gap).mp slack
  have budget : L+4*t ≤ ⌊b*s*log k⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith only [lh,th,so,mul_le_mul_of_nonneg_left room sp.le]
  refine ⟨T,U,ku,sz.trans budget,pr.trans ?_⟩
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  have net : (N:ℝ)/t ≤ k := (div_le_iff₀ tr).mpr (by nlinarith only [scale,mul_le_mul_of_nonneg_right tl kk.le])
  have rate : a*log k ≤ ((L:ℝ)*k)/N := by
    apply (le_div_iff₀ nn).mpr
    calc
      a*log k*(N:ℝ) = (a*s*log k)*k := by rw [←scale];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ll kk.le
  calc
    _ ≤ (k:ℝ)*exp (-a*log k) := mul_le_mul net (exp_le_exp.mpr (by rw [neg_div];linarith only [rate])) (exp_nonneg _) kk.le
    _ = _ := by
      rw [←exp_log kk,←exp_add,exp_log kk]
      congr 1
      ring

#print axioms fixed_at_scale

end Green39AllSampleScales
