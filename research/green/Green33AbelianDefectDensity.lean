import Green33DefectPartition

/-! For every fixed square deficit, the set of ordinary two-basis sizes
attained across all finite abelian groups has natural density zero. -/
namespace Green33AbelianDefect
open Finset Filter Green33OrderSieve
open scoped Topology

private theorem finite_prime_bound (H:ℕ) (S:Finset ℕ) (ok:∀ p∈S,splitPrime H p) :
    ∃ D:ℝ,0≤D ∧ ∀ K:ℕ,0<K → ((∑ p∈S,atPrimeCount H p K:ℕ):ℝ)≤D*Real.sqrt K := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by norm_num,by simp⟩
  | @insert p S fresh ih =>
    obtain ⟨C,cp,cnt⟩:=ih (fun r hr=>ok r (mem_insert_of_mem hr))
    have sp:=ok p (mem_insert_self ..)
    have odd:Odd p := Nat.odd_iff.mpr (sp.2.of_dvd (dvd_trans (by decide : 2∣8) (dvd_mul_right ..)))
    obtain ⟨B,bp,localBound⟩:=prime_count H sp.1 odd
    refine ⟨B+C,add_nonneg bp.le cp,fun K pos=>?_⟩
    rw [sum_insert fresh,Nat.cast_add,add_mul]
    exact add_le_add (localBound K pos) (cnt K pos)

/-- All finite abelian groups and all ordinary full two-bases are allowed.
For fixed H the sizes k realized with k² ≤ 2|G|+H have density zero. -/
theorem density_zero (H:ℕ) :
    Tendsto (fun K:ℕ=>(count H K:ℝ)/K) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let T:=H+3
  have tp:0<(T:ℝ) := by dsimp only [T];positivity
  let δ:=ε/(4*T)
  have pd:0<δ := div_pos ep (by positivity)
  haveI:NeZero (splitMod H):=⟨(Nat.mul_pos (by decide) (Nat.factorial_pos _)).ne'⟩
  obtain ⟨S,ok,thin⟩:=sparse_period_modulus (splitMod H) pd
  obtain ⟨D,dn,fixed⟩:=finite_prime_bound H S ok
  let P:=period S
  let A:ℝ:=T*P.totient
  have an:0≤A := by dsimp only [A];positivity
  have grows:Tendsto (fun K:ℕ=>Real.sqrt K) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop ((D+A)/(ε/2)),eventually_ge_atTop (1:ℕ)] with K high pos
  have kr:(1:ℝ)≤K := by exact_mod_cast pos
  have one:=Real.one_le_sqrt.mpr kr
  have sq:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) K)
  have mh:D+A≤(ε/2)*Real.sqrt K := by
    have h:=(div_le_iff₀ (show 0<ε/2 by positivity)).mp high
    linarith
  have small:D*Real.sqrt K+A≤(ε/2)*K := by
    calc
      _ ≤ (ε/2)*(Real.sqrt K)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right mh (Real.sqrt_nonneg (K:ℝ)),mul_le_mul_of_nonneg_left one an]
      _ = _ := by rw [sq]
  have div:(((K/P:ℕ):ℝ))*(P:ℝ)≤K := by exact_mod_cast Nat.div_mul_le_self K P
  have sieve:((K/P:ℕ):ℝ)*(P.totient:ℝ)≤δ*K := by
    calc
      _ ≤ ((K/P:ℕ):ℝ)*(δ*P) := mul_le_mul_of_nonneg_left thin (Nat.cast_nonneg _)
      _ = δ*((((K/P:ℕ):ℝ))*(P:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left div pd.le
  have raw:=partition H K S ok
  change count H K≤(∑ p∈S,atPrimeCount H p K)+T*((K/P+1)*P.totient) at raw
  have lift:(count H K:ℝ)≤((∑ p∈S,atPrimeCount H p K:ℕ):ℝ)+
      T*((((K/P:ℕ):ℝ)+1)*P.totient) := by exact_mod_cast raw
  have sw:=mul_le_mul_of_nonneg_left sieve tp.le
  have de:(T:ℝ)*δ=ε/4 := by dsimp only [δ];field_simp
  dsimp only [A] at small
  have bulk:=fixed K pos
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  apply (div_lt_iff₀ (by linarith only [kr])).mpr
  nlinarith only [lift,bulk,small,sw,mul_pos ep (by linarith only [kr] : (0:ℝ)<K),
    congrArg (fun x:ℝ=>x*K) de]

#print axioms density_zero
end Green33AbelianDefect
