import HosoyaInertGapEulerProduct

/-! A rational enclosure for the proportion detected by the local gaps. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open Filter Finset Topology
open scoped Classical
noncomputable section

def stepFactor (k : ℕ) : ℝ := if k.Prime ∧ k%4=3 then 1-gapMass k else 1

theorem range_product (m : ℕ) : partialProduct m=∏ k∈range (m+1),stepFactor k := by
  let f (x : ℕ) := if x%4=3 then 1-gapMass x else 1
  have filt : partialProduct m=∏ q∈m.primesLE.subtype Nat.Prime,f q.val := by
    unfold partialProduct bank
    exact prod_filter _ _
  rw [filt,prod_subtype_eq_prod_filter f,Nat.primesLE_eq_filter_range]
  simp only [filter_filter,and_self]
  rw [prod_filter]
  apply prod_congr rfl
  intro k _
  by_cases pr : k.Prime <;> by_cases mod : k%4=3 <;> simp [f,stepFactor,pr,mod]

theorem product_next (m : ℕ) : partialProduct (m+1)=partialProduct m*stepFactor (m+1) := by
  rw [range_product,range_product,prod_range_succ]

theorem partial_bounds (m : ℕ) : 0≤partialProduct m ∧ partialProduct m≤1 := by
  have low (q : Nat.Primes) := sub_nonneg.mpr (mass_bounds q.property).2
  exact ⟨prod_nonneg (fun q _ => low q),prod_le_one (fun q _ => low q) (fun q _ => sub_le_self _ (mass_bounds q.property).1)⟩

theorem factor_loss {k : ℕ} (large : 3≤k) :
    0≤1-stepFactor k ∧ 1-stepFactor k≤1/((k:ℝ)-1)^2-1/(k:ℝ)^2 := by
  let x : ℝ := k
  have hx : 3≤x := by dsimp [x];exact_mod_cast large
  have diff : 1/x^3 ≤ 1/(x-1)^2-1/x^2 := by
    have pos : 0<x-1 := by linarith
    field_simp
    nlinarith [sq_nonneg (x-1)]
  unfold stepFactor
  split_ifs with yes
  · rw [sub_sub_cancel]
    refine ⟨(mass_bounds yes.1).1,le_trans ?_ diff⟩
    have a : 0<x^3-1 := by nlinarith [show 1<x^3 from one_lt_pow₀ (by linarith : 1<x) (by decide)]
    have b : 0<x^4-1 := by nlinarith [show 1<x^4 from one_lt_pow₀ (by linarith : 1<x) (by decide)]
    change (x-1)*x^3/((x^3-1)*(x^4-1))≤1/x^3
    rw [div_le_div_iff₀ (mul_pos a b) (by positivity)]
    have fourth : 0≤x^4*(x^2-2) := mul_nonneg (by positivity) (by nlinarith [sq_nonneg (x-3)])
    have grow : x^3≤x^4 := by simpa [pow_succ] using (le_mul_of_one_le_right (by positivity : 0≤x^3) (by linarith : 1≤x))
    nlinarith only [fourth,grow]
  · rw [sub_self]
    exact ⟨le_rfl,(by positivity : 0≤1/x^3).trans diff⟩

theorem prefix_error {m : ℕ} (hm : 47 ≤ m) :
    partialProduct 47-1/47^2+1/(m:ℝ)^2 ≤ partialProduct m ∧ partialProduct m≤partialProduct 47 := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have b := factor_loss (k:=m+1) (by omega)
    have pos := partial_bounds m
    have cost := mul_le_mul_of_nonneg_right pos.2 b.1
    have hi := mul_nonneg pos.1 b.1
    rw [one_mul] at cost
    rw [product_next m]
    push_cast at b ⊢
    rw [add_sub_cancel_right] at b
    constructor <;> linarith only [ih.1,ih.2,b.2,cost,hi]

theorem gap_enclosure : (29/1000:ℝ)<1-survivalDensity ∧ 1-survivalDensity<3/100 := by
  have calc47 : (29/1000:ℝ)<1-partialProduct 47 ∧ 1-partialProduct 47+1/47^2<3/100 := by
    rw [range_product]
    norm_num [prod_range_succ,stepFactor,gapMass]
  have up := le_of_tendsto bank_limit ((eventually_ge_atTop 47).mono fun _ hm => (prefix_error hm).2)
  have low : partialProduct 47-1/47^2 ≤ survivalDensity := ge_of_tendsto bank_limit (by
    filter_upwards [eventually_ge_atTop 47] with m hm
    linarith [(prefix_error hm).1,show 0≤1/(m:ℝ)^2 by positivity])
  constructor <;> linarith

#print axioms factor_loss
#print axioms prefix_error
#print axioms gap_enclosure
end
end Arxiv.«2211.10788».NormOrderGaps
