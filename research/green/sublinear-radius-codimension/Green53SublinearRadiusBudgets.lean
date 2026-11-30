import Green53RelationBlockSizes

/-! # Controlling the cost of the exceptional columns -/

open scoped Pointwise

open Finset Green53BasisHoles Green53ExactMedianCaps Green53GrowingRadiusCodimension Green53SectionMaskCodimension
namespace Green53SyndromeRelationSampling
open scoped Classical

theorem admit_relations {K n h s : ℕ} (hk : 0<K) (hh : 16≤h) (hs : (h+1)^2≤ s)
    (schedule : relation_scale K h*s≤n) :
    let t := relation_depth h s
    let b := block_unit h s
    let a := K*(h+1)^2
    let d := quotient_target K h s-1
    s≤n/cap_scale K ∧ d+1≤n ∧ d-s≤a*t ∧ d+1+K*((h+1)*(2*t)+b+2*b)≤K*s ∧
    2+d*d≤b*n ∧ s*((2^a+1)*t)≤b*n ∧ (2^a+1)*t≤n := by
  let b := block_unit h s
  let t := relation_depth h s
  let a := K*(h+1)^2
  let d := quotient_target K h s-1
  let M := (2^a+1)*t
  have H : 0<h := by omega
  have S : 0< s := (show 0<(h+1)^2 by positivity).trans_le hs
  obtain ⟨sb,ht,st⟩ := block_arithmetic H hs
  obtain ⟨enough,yes⟩ := word_budget_positive hk hh hs
  have target : d+1=K*(s-7*b) := Nat.sub_add_cancel yes
  have ds : d+1≤K*s := target.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have rt := Nat.mul_le_mul_left K st
  have rate : d-s≤a*t := by change d-s≤(K*(h+1)^2)*t; nlinarith only [ds,rt,Nat.sub_le d s]
  have eq : s-7*b+7*b=s := Nat.sub_add_cancel enough.le
  have head : d+1+K*((h+1)*(2*t)+b+2*b)≤K*s := by
    have he := congrArg (fun z => K*z) eq
    change (h+1)*t≤2*b at ht
    have mul := Nat.mul_le_mul_left (2*K) ht
    nlinarith only [target,he,mul]
  have vol : h*(K^2+2+2*(2^a+1))*s≤n := (Nat.mul_le_mul_right s (le_max_right ..)).trans schedule
  have cc : cap_scale K*s≤n := (Nat.mul_le_mul_right s (le_max_left ..)).trans schedule
  have cp : 0<cap_scale K := by unfold cap_scale Green53BasisHoles.hole_scale; positivity
  have tlen : t≤2*s := by dsimp [t,relation_depth]; have z := Nat.div_le_self s ((h+1)^2); omega
  have Mlen : M≤2*(2^a+1)*s := by
    dsimp [M]; nlinarith only [Nat.mul_le_mul_left (2^a+1) tlen]
  have hM : h*M≤n := by nlinarith only [vol,Nat.mul_le_mul_left h Mlen,Nat.zero_le (h*K^2*s)]
  have sl : s*M≤b*n := by
    change s≤h*b at sb
    have v := Nat.mul_le_mul_right M sb
    have w := Nat.mul_le_mul_left b hM
    nlinarith only [v,w]
  have vb : h*((K^2+2)*s)≤n := by nlinarith only [vol,Nat.zero_le (h*2*(2^a+1)*s)]
  have idx : 2+d*d≤((K^2+2)*s)*s := by
    have q := Nat.mul_le_mul (Nat.le_of_succ_le ds) (Nat.le_of_succ_le ds)
    have ss := Nat.mul_le_mul S S
    nlinarith only [q,ss]
  have spatial : 2+d*d≤b*n := by
    have x := Nat.mul_le_mul_left ((K^2+2)*s) sb
    have y := Nat.mul_le_mul_left b vb
    nlinarith only [idx,x,y]
  have dim : d+1≤n := by
    have slK : K≤K^2+2 := by nlinarith only [Nat.le_mul_self K]
    have low : (K^2+2)*s≤h*((K^2+2)*s) := Nat.le_mul_of_pos_left _ H
    exact ds.trans ((Nat.mul_le_mul_right s slK).trans (low.trans vb))
  exact ⟨(Nat.le_div_iff_mul_le cp).mpr (by simpa [Nat.mul_comm] using cc),dim,rate,head,spatial,sl,
    (Nat.le_mul_of_pos_left _ H).trans hM⟩

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.admit_relations
