import HosoyaPolynomialFiniteSieve
import HosoyaPolynomialPrimeRoots

/-! A density-one supply of prime divisors of polynomial values absent from a Hosoya progression. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset Polynomial Filter Topology
open scoped Classical
noncomputable section

theorem exceptional_density_zero (f : ℤ[X]) (hd : 0<f.natDegree) (r d k : ℕ) (dp : 0<d) :
    Tendsto (fun X : ℕ => ((exceptional f r d k X).card:ℝ)/X) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_atTop.mpr; intro ε ep
  obtain ⟨B,bigB⟩ := exists_nat_gt (32/ε)
  have bp : 0<B := by exact_mod_cast (lt_trans (by positivity : (0:ℝ)<32/ε) bigB)
  obtain ⟨S,good,high⟩ := unbounded_polynomial_prime_mass f hd (max 5 (Nat.fib (d*B)))
    (max (32/ε) (4*(k:ℝ)))
  let M := ∑ p∈S,weight p
  have mb : 32/ε<M := (le_max_left ..).trans_lt high
  have mk : 4*(k:ℝ)≤M := (le_max_right ..).trans high.le
  have mp : 0<M := (by positivity : (0:ℝ)<32/ε).trans mb
  let a (p:ℕ) := if pm : p∈S then Classical.choose (good p pm).2.2 else 0
  have root (p : ℕ) (pm : p∈S) : (p:ℤ)∣f.eval (a p:ℤ) := by
    simpa [a,pm] using Classical.choose_spec (good p pm).2.2
  let L := ∏ p∈S,p
  have lp : 0<L := prod_pos fun i hi => (good i hi).1.pos
  obtain ⟨T,top⟩ := exists_nat_gt (32*(S.card:ℝ)/(M*ε))
  refine ⟨max L T,?_⟩
  intro X large
  have xl : L≤X := (le_max_left ..).trans large
  have xp := lp.trans_le xl
  let Y := L*(X/L+1)
  have xy : X<Y := Nat.lt_mul_div_succ X lp
  have small : Y≤2*X := by
    dsimp [Y]; rw [Nat.mul_add,Nat.mul_one]; have := Nat.mul_div_le X L;omega
  have yr : (0:ℝ)<Y := by exact_mod_cast xp.trans xy
  have xr : (0:ℝ)<X := by exact_mod_cast xp
  have br : (0:ℝ)<B := by exact_mod_cast bp
  have low := finite_sieve (f:=f) (r:=r) (X:=Y) S a dp bp (xp.trans xy) (fun p pm =>
    ⟨(good p pm).1, (dvd_prod_of_mem (fun i : ℕ => i) pm).trans (dvd_mul_right ..),
     (lt_of_le_of_lt (le_max_left ..) (good p pm).2.1).ne',
     (le_max_right ..).trans_lt (good p pm).2.1,root p pm⟩) mp mk
  change ((exceptional f r d k Y).card:ℝ)/Y ≤ 4/M+4/B+4*S.card/(M*Y) at low
  have t1 : 4/M<ε/8 := (div_lt_iff₀ mp).mpr (by nlinarith [(div_lt_iff₀ ep).mp mb])
  have t2 : 4/(B:ℝ)<ε/8 := (div_lt_iff₀ br).mpr (by nlinarith [(div_lt_iff₀ ep).mp bigB])
  have Tle : (T:ℝ)≤Y := by exact_mod_cast ((le_max_right L T).trans large).trans xy.le
  have t3 : 4*(S.card:ℝ)/(M*Y)<ε/8 := (div_lt_iff₀ (mul_pos mp yr)).mpr (by
    nlinarith [(div_lt_iff₀ (mul_pos mp ep)).mp (top.trans_le Tle)])
  have bound : ((exceptional f r d k Y).card:ℝ)<(ε/2)*Y :=
    (div_lt_iff₀ yr).mp (by linarith)
  have sub : exceptional f r d k X ⊆ exceptional f r d k Y :=
    fun _ hn => mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hn).1).trans xy),(mem_filter.mp hn).2⟩
  have le : ((exceptional f r d k X).card:ℝ)≤(exceptional f r d k Y).card := by exact_mod_cast card_le_card sub
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ xr).mpr
  have topY : (Y:ℝ)≤2*X := by exact_mod_cast small
  nlinarith [mul_le_mul_of_nonneg_left topY ep.le]

/-- At density one in the index, at least k distinct primes divide f(n) but miss
the whole upstream Hosoya value at r+dn. -/
theorem missing_prime_density_one (f : ℤ[X]) (hd : 0<f.natDegree) (r d k : ℕ) (dp : 0<d) :
    Tendsto (fun X : ℕ => (Nat.count (manyMissing f r d k) X:ℝ)/X) atTop (𝓝 1) := by
  classical
  have h := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (exceptional_density_zero f hd r d k dp)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with X hp
  have xp : (X:ℝ)≠0 := by exact_mod_cast (show X≠0 by omega)
  have sum := (range X).card_filter_add_card_filter_not (manyMissing f r d k)
  rw [card_range] at sum
  rw [Nat.count_eq_card_filter_range]
  change 1-((exceptional f r d k X).card:ℝ)/X=_
  have cast : (((range X).filter (manyMissing f r d k)).card:ℝ)+((exceptional f r d k X).card:ℝ)=X := by exact_mod_cast sum
  field_simp;linarith

#print axioms exceptional_density_zero
#print axioms missing_prime_density_one
end
end Arxiv.«2211.10788».PolynomialEscape
