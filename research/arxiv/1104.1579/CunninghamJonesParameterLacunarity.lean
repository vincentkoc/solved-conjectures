import CunninghamJonesConsecutiveConstants

/-! Exceptional prescribed Jones parameters are separated by a factor of two. -/
namespace CunninghamChain.JonesParameterGap

private theorem scaled_gap {A s v w : ℕ} (hs : 1<s) (hv : 3*v^2=A^2+11)
    (hw : 3*w^2=(s*A)^2+11) : A<4*s := by
  have hves : A < 2*v := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith
  have hwes : s*A < 2*w := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith
  have mul := congrArg (fun z : ℕ => s^2*z) hv
  have neq : w<s*v := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith [show 1<s^2 from Nat.one_lt_pow (by decide) hs]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show w+1 ≤ s*v by omega)
  have diff : 3*(1+d)*(s*v+w)+11=11*s^2 := by
    nlinarith [congrArg (fun z : ℕ => z*(s*v+w)) hd]
  have le : 3*(s*v+w)+11 ≤ 11*s^2 := by
    rw [←diff]
    nlinarith
  have sum : s*A < s*v+w := by
    have pass := Nat.mul_lt_mul_of_pos_left hves (by omega : 0<s)
    nlinarith only [pass,hwes]
  by_contra! h
  have := Nat.mul_le_mul_left s h
  nlinarith


open Polynomial
/-- A coefficient with a reducible coprime degree gives a dyadic solution of a single norm equation. -/
theorem norm_of_reducible {t j : ℕ} (ht : 3≤t) (odd : Odd t) (hj : 0<j)
    (cop : j.Coprime (jonesConstant t).totient)
    (red : ¬Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))) :
    ∃ u : ℕ, 1<u ∧ 3*(2*u+1)^2=2^(t+3)+11 := by
  have div : 3 ∣ 2^t+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have eq := Nat.div_mul_cancel div
  have m : 3≤jonesConstant t := by
    have := Nat.pow_le_pow_right (by decide : 0<2) ht
    unfold jonesConstant; omega
  obtain ⟨u,hu,prod⟩ := JonesRoughDegrees.consecutive_of_reducible m hj cop red
  refine ⟨u,hu,?_⟩
  unfold jonesConstant at prod
  rw [pow_add]; norm_num1
  nlinarith

/-- Two exceptional odd parameters cannot lie in a common dyadic interval [t,2t]. -/
theorem dyadic_gap {t t' v w : ℕ} (ot : Odd t) (ot' : Odd t') (lt : t<t')
    (hv : 3*v^2=2^(t+3)+11) (hw : 3*w^2=2^(t'+3)+11) : 2*t<t' := by
  obtain ⟨k,rfl⟩ := ot
  obtain ⟨l,rfl⟩ := ot'
  let A := 2^(k+2)
  let s := 2^(l-k)
  have eq : s*A=2^(l+2) := by dsimp [s,A]; rw [←pow_add]; congr 1; omega
  have v' : 3*v^2=A^2+11 := by
    simpa only [A,←pow_mul,show (k+2)*2=2*k+1+3 by omega] using hv
  have w' : 3*w^2=(s*A)^2+11 := by
    rw [eq,←pow_mul, show (l+2)*2=2*l+1+3 by omega]
    exact hw
  have gap := scaled_gap (s:=s) (by apply Nat.one_lt_pow <;> omega) v' w'
  have exp : k+2<l-k+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    simpa only [A,s,pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm] using gap
  omega


/-- An exceptional Jones parameter admits at least one positive coprime degree
at which the polynomial is reducible. -/
def exceptional (t : ℕ) : Prop := 3≤t ∧ Odd t ∧ ∃ j : ℕ, 0<j ∧ j.Coprime (jonesConstant t).totient ∧
  ¬Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))

theorem exceptional_gap {t t' : ℕ} (ht : exceptional t) (ht' : exceptional t') (lt : t<t') :
    2*t<t' := by
  obtain ⟨ht,ot,j,hj,cp,re⟩ := ht
  obtain ⟨ht',ot',j',hj',cp',re'⟩ := ht'
  obtain ⟨u,_,a⟩ := norm_of_reducible ht ot hj cp re
  obtain ⟨v,_,b⟩ := norm_of_reducible ht' ot' hj' cp' re'
  exact dyadic_gap ot ot' lt a b

open scoped Classical in
theorem exceptional_count (N : ℕ) :
    ((Finset.range (N+1)).filter exceptional).card ≤ N.log2+1 := by
  classical
  let s := (Finset.range (N+1)).filter exceptional
  have mem {a : ℕ} (h : a ∈ s) : a ≤ N ∧ exceptional a := by
    simpa only [s,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff] using h
  have strict {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (lt : a<b) : a.log2 < b.log2 := by
    have ea := (mem ha).2
    have eb := (mem hb).2
    have bound := exceptional_gap ea eb lt
    have ap : a≠0 := by have := ea.1; omega
    have bp : b≠0 := by omega
    apply (Nat.le_log2 bp).mpr
    rw [pow_succ]
    have := Nat.log2_self_le ap
    omega
  have inj : Set.InjOn Nat.log2 (s:Set ℕ) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact ((strict ha hb lt).ne eq).elim
    · exact same
    · exact ((strict hb ha gt).ne eq.symm).elim
  have maps : Set.MapsTo Nat.log2 (s:Set ℕ) (Finset.range (N.log2+1):Finset ℕ) := by
    intro a ha
    change a.log2 ∈ Finset.range (N.log2+1)
    rw [Finset.mem_range,Nat.lt_succ_iff,Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (mem ha).1
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn Nat.log2 maps inj

#print axioms exceptional_count
#print axioms norm_of_reducible
#print axioms dyadic_gap
#print axioms exceptional_gap

open Filter Topology
open scoped Classical in
theorem exceptional_density_zero :
    Tendsto (fun N : ℕ => (((Finset.range (N+1)).filter exceptional).card:ℝ)/N) atTop (𝓝 0) := by
  classical
  have logL : Tendsto (fun N : ℕ => Real.logb 2 N/N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have oneL : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 0 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply squeeze_zero (fun n => by positivity) _ (by simpa only [add_zero] using logL.add oneL)
  intro n
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have h := Nat.cast_le (α:=ℝ) |>.mpr (exceptional_count n)
  push_cast at h
  linarith [Real.log2_le_logb n]

#print axioms exceptional_density_zero
end CunninghamChain.JonesParameterGap
