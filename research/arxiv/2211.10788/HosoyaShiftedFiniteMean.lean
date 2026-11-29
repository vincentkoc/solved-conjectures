import HosoyaShiftedLocalResidues
import HosoyaShiftedTailEstimate

/-! Uniform approximation of the finite prime-divisor sum by reduced residues. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset Filter Real Topology PolynomialEscape.PrimeInputs IndexDivisors
open CunninghamChain.PrimeSeedSieve ElliottHalberstamConjecture
noncomputable section

def finiteBases (B : ℕ) := (range B).filter Nat.Prime

def finiteMean (x c r d B : ℕ) : ℝ := (∑ q∈finiteBases B,((seedHits x c r d q).card:ℝ))/x.primeCounting

def sampleMean (x c r d : ℕ) : ℝ := (∑ p∈x.primesLE,((commonPrimes c r d p).card:ℝ))/x.primeCounting

theorem split_mean (x c r d B : ℕ) : sampleMean x c r d =
    finiteMean x c r d B+(tailCount x c r d B:ℝ)/x.primeCounting := by
  unfold sampleMean finiteMean tailCount
  rw [←count_exchange (finiteBases B) x c r d (fun _ h => (mem_filter.mp h).2),←add_div,Nat.cast_sum,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  let A := commonPrimes c r d p
  have eq : A∩finiteBases B=A.filter (·<B) := by
    ext q
    constructor
    · exact fun h => mem_filter.mpr ⟨(mem_inter.mp h).1,mem_range.mp (mem_filter.mp (mem_inter.mp h).2).1⟩
    · intro h
      obtain ⟨hq,lo⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨hq,mem_filter.mpr ⟨mem_range.mpr lo,(Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1⟩⟩
  change (A.card:ℝ)=((A∩finiteBases B).card:ℝ)+((A.filter (B≤·)).card:ℝ)
  rw [eq]
  exact_mod_cast (by simpa only [not_lt] using (card_filter_add_card_filter_not (s:=A) (p:=fun n => n<B)).symm :
    A.card=(A.filter (·<B)).card+(A.filter (B≤·)).card)

private theorem fixed_error_limit (bv : BombieriVinogradov) {M : ℕ} (mp : 0<M) :
    Tendsto (fun x : ℕ => (M:ℝ)*(E x M+1)/x.primeCounting) atTop (𝓝 0) := by
  have top := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have one : Tendsto (fun x : ℕ => 1/(x.primeCounting:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
  have lim := ((distributionError_limit bv).add one).const_mul (M:ℝ)
  rw [add_zero,mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun x => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [E_nonneg x M mp])) (by positivity)) _ lim
  filter_upwards [mesh_top.eventually_ge_atTop (M+1)] with x hx
  have t1 : 1≤ mesh x := by omega
  have mlow : M≤ mesh x^2*mesh x^2 := calc
    M ≤ mesh x := by omega
    _ = mesh x^1 := (pow_one _).symm
    _ ≤ mesh x^(2+2) := Nat.pow_le_pow_right t1 (by decide)
    _ = _ := pow_add ..
  have inc : E x M ≤ distributionError x := single_le_sum (fun n hn => E_nonneg x n (mem_Icc.mp hn).1)
    (mem_Icc.mpr ⟨mp,mlow.trans (mesh_level x)⟩)
  change _≤(M:ℝ)*(distributionError x/x.primeCounting+1/x.primeCounting)
  rw [←add_div,mul_div_assoc]
  gcongr

theorem finite_mean_approx (bv : BombieriVinogradov) (B : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ x : ℕ in atTop,∀ c r d,
      |finiteMean x c r d B-∑ q∈range B,localDensity c r d q| < ε := by
  let S := finiteBases B
  have pr {q : ℕ} (h : q∈S) : q.Prime := (mem_filter.mp h).2
  have lim := tendsto_finsetSum S (fun q h => fixed_error_limit bv (Nat.mul_pos (pr h).pos (returnRank_spec (pr h)).1))
  simp only [sum_const_zero] at lim
  filter_upwards [lim.eventually_lt_const ep,Nat.tendsto_primeCounting.eventually_gt_atTop 0] with x bound xp
  intro c r d
  have pp : 0<(x.primeCounting:ℝ) := by exact_mod_cast xp
  have sel : ∑ q∈range B,localDensity c r d q=∑ q∈S,localDensity c r d q := by
    unfold S finiteBases
    rw [sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases h : q.Prime <;> simp [h,localDensity]
  rw [sel,finiteMean,sum_div,←sum_sub_distrib]
  apply lt_of_le_of_lt _ bound
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro q hq
  have e : ((seedHits x c r d q).card:ℝ)/x.primeCounting-localDensity c r d q=
      (((seedHits x c r d q).card:ℝ)-x.primeCounting*localDensity c r d q)/x.primeCounting := by
    field_simp
  rw [e,abs_div,abs_of_pos pp]
  exact div_le_div_of_nonneg_right (local_error x c r d q (pr hq)) pp.le

#print axioms split_mean
#print axioms finite_mean_approx
end
end Arxiv.«2211.10788».ShiftedPrimeTails
