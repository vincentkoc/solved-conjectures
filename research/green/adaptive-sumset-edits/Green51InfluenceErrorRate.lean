import Green51UniformInfluenceDeviation

/-! # A finite inverse-square failure probability for the observed influence law -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

noncomputable def edit_fraction (n s : ℕ) (α : ℝ) :=
  ((sample_outliers n s α).card:ℝ)/((2^n).choose s:ℝ)

theorem tilt_scale {n s : ℕ} (pos : 0<n) (big : 1296*n^5≤ s) :
    let L : ℝ := 2*(4*n:ℕ)+1
    let t := 1/(2*(n:ℝ)*L^2)
    0≤t ∧ t*L≤1 ∧ (s:ℝ)*(t*L)^2-t*(s/n) ≤ -4*n := by
  let L : ℝ := 2*(4*n:ℕ)+1
  let t := 1/(2*(n:ℝ)*L^2)
  have ne : (n:ℝ)≠0 := by exact_mod_cast pos.ne'
  have n1 : (1:ℝ)≤n := by exact_mod_cast pos
  have l1 : (1:ℝ)≤L := by dsimp [L];push_cast;linarith
  have lp : 0<L := by linarith
  have l9 : L≤9*n := by dsimp [L];push_cast;linarith
  change 0≤t ∧ t*L≤1 ∧ (s:ℝ)*(t*L)^2-t*((s:ℝ)/n) ≤ -4*n
  have b : (1296:ℝ)*n^5≤ s := by exact_mod_cast big
  refine ⟨by dsimp [t];positivity,?_,?_⟩
  · change 1/(2*(n:ℝ)*L^2)*L≤1
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right n1 (sq_nonneg L),mul_self_le_mul_self (by norm_num) l1,sq_nonneg (L-1)]
  · dsimp [t]
    field_simp [ne,lp.ne']
    have sq := mul_self_le_mul_self lp.le l9
    have prod := mul_le_mul_of_nonneg_left sq (show 0≤(n:ℝ)^3 by positivity)
    nlinarith only [prod,b]

theorem finite_rate {n s K : ℕ} (pos : 0<n) (big : 1296*n^5≤ s) (room : s≤2^n)
    (mass : s^2≤2*K*2^n) (sparse : n*s≤2^n) :
    edit_fraction n s (3*s/n) ≤ ((2*K:ℝ)^(2*K)+2)/((2:ℝ)^n)^2 := by
  let N : ℝ := 2^n
  let L : ℝ := 2*(4*n:ℕ)+1
  let t := 1/(2*(n:ℝ)*L^2)
  have np : 0<(n:ℝ) := by exact_mod_cast pos
  have op : 0<N := by dsimp [N];positivity
  have s8 : 2*(4*n)≤ s := by
    have n5 : n≤n^5 := Nat.le_self_pow (by decide) n
    omega
  obtain ⟨tp,sm,ex⟩ := tilt_scale pos big
  have raw := observed_concentration (r:=4*n) room s8 mass tp sm (τ:=(s:ℝ)/n)
  have range : (s:ℝ)^2/N ≤ (s:ℝ)/n := by
    rw [div_le_div_iff₀ op np]
    have sp : (n:ℝ)*s≤N := by dsimp [N];exact_mod_cast sparse
    nlinarith only [mul_le_mul_of_nonneg_left sp (show 0≤(s:ℝ) by positivity)]
  have incl : sample_outliers n s (3*s/n) ⊆ sample_outliers n s (2*((s:ℝ)/n)+(s:ℝ)^2/N) := by
    intro A hA
    obtain ⟨mem,x,bad⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem,x,lt_of_le_of_lt (by rw [mul_div_assoc (3:ℝ)];linarith only [range]) bad⟩
  have p4 : (2:ℝ)^(4*n)=N^4 := by dsimp [N];rw [←pow_mul,mul_comm]
  have decay : exp (-4*(n:ℝ)) ≤ 1/N^4 := by
    have two : (2:ℝ)≤exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have h := pow_le_pow_left₀ (by norm_num) two (4*n)
    rw [←Real.exp_nat_mul] at h
    push_cast at h
    rw [show -4*(n:ℝ)=-(4*(n:ℝ)) by ring,Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [←p4]
    simpa using h
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card incl)) (by positivity)).trans (raw.trans ?_)
  change N*(N*((2*K:ℝ)^(2*K)/(2:ℝ)^(4*n))+2*exp ((s:ℝ)*(t*L)^2-t*((s:ℝ)/n))) ≤ ((2*K:ℝ)^(2*K)+2)/N^2
  rw [p4]
  have e := (exp_le_exp.mpr ex).trans decay
  have n1 : 1≤N := by dsimp [N];exact one_le_pow₀ (by norm_num)
  have w : N≤N^2 := by nlinarith only [mul_le_mul_of_nonneg_left n1 op.le]
  calc _ ≤ N*(N*((2*K:ℝ)^(2*K)/N^4)+2*(1/N^4)) := by gcongr
       _ ≤ _ := by field_simp [op.ne'];nlinarith only [w,n1]

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.edit_fraction
#print axioms Green51RootedSumsetInfluence.tilt_scale
#print axioms Green51RootedSumsetInfluence.finite_rate
