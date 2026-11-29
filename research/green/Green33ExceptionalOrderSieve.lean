import Green33SievePrimeSupply
import Green33SieveExceptionCover

/-! Zero relative density among the square-root number of candidate orders
for asymmetric full cyclic bases at the rounded size bound. -/
namespace Green33OrderSieve
open Filter Finset Green33CoreSpectrum Green33LongShift
open scoped Topology

private theorem count_bound {S:Finset ℕ} (ok:∀ p∈S,eligible p) {δ:ℝ} (pd:0<δ)
    (thin:((period S).totient:ℝ)≤δ*period S) {D:ℝ}
    (spectral:∀ N:ℕ,0<N → (factorCount (factors S) N:ℝ)≤D*Real.sqrt (Real.sqrt N))
    (N:ℕ) (pos:0<N) :
    (exceptionCount N:ℝ)≤D*Real.sqrt (Real.sqrt N)+
      (((10:ℝ)^216)^2+2+10*(period S).totient)+30*δ*Real.sqrt N := by
  let K:=⌈Real.sqrt (2*(N:ℝ))⌉₊
  let P:=period S
  have raw:=partition_bound S ok N
  change exceptionCount N≤factorCount (factors S) N+((10^216)^2+2)+10*((K/P+1)*P.totient) at raw
  have lifted:(exceptionCount N:ℝ)≤(factorCount (factors S) N:ℝ)+(((10:ℝ)^216)^2+2)+
      10*((((K/P:ℕ):ℝ)+1)*P.totient) := by exact_mod_cast raw
  have div:(((K/P:ℕ):ℝ))*(P:ℝ)≤K := by exact_mod_cast Nat.div_mul_le_self K P
  have sieve:((K/P:ℕ):ℝ)*(P.totient:ℝ)≤δ*K := by
    calc
      _ ≤ ((K/P:ℕ):ℝ)*(δ*P) := mul_le_mul_of_nonneg_left thin (Nat.cast_nonneg _)
      _ = δ*((((K/P:ℕ):ℝ))*(P:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left div pd.le
  have nn:(1:ℝ)≤N := by exact_mod_cast pos
  have sr:1≤Real.sqrt N:=Real.one_le_sqrt.mpr nn
  have root:Real.sqrt (2*(N:ℝ))≤2*Real.sqrt N := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have ceiling:=Nat.ceil_lt_add_one (Real.sqrt_nonneg (2*(N:ℝ)))
  change (K:ℝ)<_ at ceiling
  have size:(K:ℝ)≤3*Real.sqrt N := by linarith
  have weighted:=mul_le_mul_of_nonneg_left size pd.le
  have bulk:=spectral N pos
  change (exceptionCount N:ℝ)≤D*Real.sqrt (Real.sqrt N)+
      (((10:ℝ)^216)^2+2+10*P.totient)+30*δ*Real.sqrt N
  linarith only [lifted,sieve,bulk,weighted]

/-- Among all positive cyclic orders up to N, the number carrying a full
asymmetric basis of size at most ⌈√(2q)⌉ is little-o of √N. -/
theorem exceptional_little_o :
    Tendsto (fun N:ℕ=>(exceptionCount N:ℝ)/Real.sqrt N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ:=ε/100
  have pd:0<δ := by dsimp only [δ];positivity
  obtain ⟨S,ok,thin⟩:=sparse_period pd
  obtain ⟨D,dp,spectral⟩:=finite_factors (factors S) (factor_eligible ok)
  let A:ℝ:=((10:ℝ)^216)^2+2+10*(period S).totient
  have ap:0≤A := by dsimp only [A];positivity
  have grows:Tendsto (fun N:ℕ=>Real.sqrt (Real.sqrt N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [grows.eventually_ge_atTop ((D+A)/(ε/2)),eventually_ge_atTop (1:ℕ)] with N high pn
  let R:=Real.sqrt (Real.sqrt N)
  have nn:(1:ℝ)≤N := by exact_mod_cast pn
  have one:1≤R:=Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr nn)
  have square:R^2=Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have root:0<Real.sqrt (N:ℝ) := Real.sqrt_pos_of_pos (by linarith)
  have mh:D+A≤(ε/2)*R := by
    have h:=(div_le_iff₀ (show 0<ε/2 by positivity)).mp high
    linarith
  have small:D*R+A≤(ε/2)*Real.sqrt N := by
    rw [←square]
    nlinarith only [mul_le_mul_of_nonneg_right mh (by linarith only [one] : 0≤R),
      mul_le_mul_of_nonneg_left one ap]
  have cnt:=count_bound ok pd thin spectral N pn
  change (exceptionCount N:ℝ)≤D*R+A+30*δ*Real.sqrt N at cnt
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) root.le)]
  apply (div_lt_iff₀ root).mpr
  dsimp only [δ] at cnt
  nlinarith only [cnt,small,mul_pos ep root]

#print axioms exceptional_little_o
end Green33OrderSieve
