import Green51HammingAddressAllocation
import Green51HammingAddressScale
import Green51UniformHyperplaneMinimax

/-! # Density loss at the strict representation threshold in every large dimension -/

open scoped Pointwise

open Filter Real Finset Green50Downsets Green51PopularLayers Green53ParityThreshold Module
open scoped Classical Topology
namespace Green51MixedHamming

theorem width_small : Tendsto (fun n : ℕ => (address_width n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have bound : Tendsto (fun n : ℕ => 2*((Nat.log 2 n:ℝ)/n)+3/(n:ℝ)) atTop (𝓝 0) := by
    simpa using (Green51UnevenAddresses.floor_limit.const_mul 2).add
      ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ bound
  filter_upwards [eventually_ge_atTop 1] with n hn
  have width : (address_width n:ℝ)≤2*(Nat.log 2 n:ℝ)+3 := by
    exact_mod_cast (show address_width n≤2*Nat.log 2 n+3 by unfold address_width;omega)
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  field_simp;linarith only [width]

theorem rank_infinite : Tendsto (fun n => n-address_width n) atTop atTop := by
  have half := width_small.eventually_lt_const (by norm_num : (0:ℝ)<1/2)
  apply tendsto_atTop.2
  intro b
  filter_upwards [half,eventually_ge_atTop (2*b+1)] with n small big
  have hn : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have mid : (address_width n:ℝ)<(n:ℝ)/2 := by
    have hh := (div_lt_iff₀ hn).mp small
    linarith
  have : 2*address_width n<n := by exact_mod_cast (show 2*(address_width n:ℝ)<n by linarith)
  omega

theorem root_central :
    Tendsto (fun n : ℕ => sqrt (n:ℝ)*Green51HammingCapacity.central (n-address_width n)) atTop (𝓝 (1/sqrt (2*π))) := by
  have rat : Tendsto (fun n : ℕ => ((n-address_width n:ℕ):ℝ)/n) atTop (𝓝 1) := by
    apply (show Tendsto (fun n : ℕ => 1-(address_width n:ℝ)/n) atTop (𝓝 1) from
      by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub width_small).congr'
    filter_upwards [eventually_ge_atTop 64] with n hn
    have h := width_fit hn
    rw [Nat.cast_sub (by omega)]
    have np : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    field_simp [np]
  have root : Tendsto (fun n : ℕ => sqrt ((n-address_width n:ℕ):ℝ)/sqrt (n:ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,sqrt_div (Nat.cast_nonneg _),sqrt_one] using
      (continuous_sqrt.tendsto (1:ℝ)).comp rat
  have prod := (Green51MiddleMass.central_limit.comp rank_infinite).div root (by norm_num : (1:ℝ)≠0)
  apply (show Tendsto _ _ (𝓝 (1/sqrt (2*π))) from by simpa only [div_one] using prod).congr'
  filter_upwards [eventually_ge_atTop 64] with n hn
  have h := width_fit hn
  have pos : (0:ℝ)<(n-address_width n:ℕ) := by exact_mod_cast (by omega : 0<n-address_width n)
  change sqrt ((n-address_width n:ℕ):ℝ)*_/(sqrt ((n-address_width n:ℕ):ℝ)/sqrt (n:ℝ))=_
  field_simp [(sqrt_pos.mpr pos).ne']

theorem large_dimensions {c : ℝ} (above : 2/sqrt (2*π)<c) : ∀ᶠ n : ℕ in atTop,
    ∃ A : Finset (Cube n), (n:ℝ)*sqrt (n:ℝ)*(1/2-(A.dens:ℝ))≤c*Nat.log 2 n ∧
      ∀ H : Submodule F (Cube n), n≤finrank F H+1 → ∃ z∈H, 2*n*(representatives A z).card≤2^n := by
  have logs : Tendsto (Nat.log 2) atTop atTop := by
    apply tendsto_atTop.2
    intro k; filter_upwards [eventually_ge_atTop (2^k),eventually_ge_atTop 1] with n hn pn
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hn
  have inv : Tendsto (fun n : ℕ => (4:ℝ)/(Nat.log 2 n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp logs)
  have lim := ((tendsto_const_nhds (x:=(2:ℝ))).add inv).mul root_central
  have near := lim.eventually_lt_const (show (2+0)*(1/sqrt (2*π))<c by simpa only [add_zero,mul_one_div] using above)
  filter_upwards [near,eventually_ge_atTop 64,logs.eventually_ge_atTop 1] with n small big lp
  obtain ⟨A,m,l,dim,alloc,size,fail⟩ := all_dimensions big
  refine ⟨A,?_,fail⟩
  let s := address_width n
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have dp : 0<(Nat.log 2 n:ℝ) := by exact_mod_cast lp
  have mc : m=n-address_width n := by omega
  have cent := Green51MiddleMass.central_pos m
  have power : (2:ℝ)^n=2^m*2^s := by rw [←pow_add];exact congrArg (fun k : ℕ => (2:ℝ)^k) dim
  have identity : 1/2-(A.dens:ℝ)=(l:ℝ)/(2:ℝ)^s*Green51HammingCapacity.central m := by
    have eq : 2*(A.card:ℝ)+(l:ℝ)*(m.choose (m/2):ℝ)=(2:ℝ)^n := by exact_mod_cast size
    rw [nnratCast_dens]
    simp only [Green50Downsets.Cube,Fintype.card_pi,Fintype.card_fin,ZMod.card,prod_const,card_univ,Nat.cast_pow,Nat.cast_ofNat]
    unfold Green51HammingCapacity.central
    rw [power] at *
    field_simp; nlinarith only [eq]
  have w : (n:ℝ)*((l:ℝ)/(2:ℝ)^s)≤2*(Nat.log 2 n:ℝ)+4 := by
    have cap : (n:ℝ)*l≤((s:ℝ)+1)*(2:ℝ)^s := by exact_mod_cast alloc
    have width : (s:ℝ)+1≤2*(Nat.log 2 n:ℝ)+4 := by
      exact_mod_cast (show s+1≤2*Nat.log 2 n+4 by dsimp [s,address_width];omega)
    apply le_trans _ width
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)];exact cap
  change (2+4/(Nat.log 2 n:ℝ))*(sqrt (n:ℝ)*Green51HammingCapacity.central (n-address_width n))<c at small
  rw [←mc] at small
  have last := mul_lt_mul_of_pos_right small dp
  have divEq : (4/(Nat.log 2 n:ℝ))*(Nat.log 2 n:ℝ)=4 := div_mul_cancel₀ _ dp.ne'
  rw [identity]
  nlinarith only [last,mul_le_mul_of_nonneg_right w (mul_nonneg (sqrt_nonneg (n:ℝ)) cent.le),
    congrArg (fun a : ℝ => a*(sqrt (n:ℝ)*Green51HammingCapacity.central m)) divEq]

end Green51MixedHamming

#print axioms Green51MixedHamming.width_small
#print axioms Green51MixedHamming.rank_infinite
#print axioms Green51MixedHamming.root_central
#print axioms Green51MixedHamming.large_dimensions
