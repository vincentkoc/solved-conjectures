import Green51PopularHyperplaneHalf
import Green51HalfDensityAddressBound

/-! # The supremal leading constant for a half-density popular hyperplane -/

open scoped Pointwise

open Finset Filter Green50Downsets Green51PopularLayers Green53ParityThreshold Module
open scoped Classical Topology
namespace Green51PopularHyperplanes

def atScale (a : ℝ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Cube n), 2^n ≤ 2*A.card →
    ∃ H : Submodule F (Cube n), n ≤ finrank F H+1 ∧ ∀ z ∈ H,
       a*(2:ℝ)^n < n*(representatives A z).card

theorem below_half {a : ℝ} (ha : a < 1/2) : atScale a := by
  let b := max 0 a
  have b0 : 0 ≤ b := le_max_left _ _
  have ab : a ≤ b := le_max_right _ _
  have bsmall : b < 1/2 := max_lt (by norm_num) ha
  have den : 0 < 1-2*b := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2*b/(1-2*b))
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  intro A half
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have nn : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by omega)
  have margin := (div_lt_iff₀ den).mp (hN.trans_le nn)
  let m := ⌊b*(2:ℝ)^n/n⌋₊
  have fl : (m:ℝ)*n ≤ b*2^n := (le_div_iff₀ np).mp (Nat.floor_le (by positivity))
  have scale : 2*((n:ℝ)+1)*b < n := by linarith
  have small : 2*(n+1)*m < 2^n := by
    have scaled := mul_lt_mul_of_pos_right scale (show 0<(2:ℝ)^n by positivity)
    have cmp := mul_le_mul_of_nonneg_left fl (show 0≤2*((n:ℝ)+1) by positivity)
    have h : (2*((n:ℝ)+1)*(m:ℝ))*n < 2^n*n := by nlinarith only [scaled,cmp]
    exact_mod_cast (lt_of_mul_lt_mul_right h np.le)
  obtain ⟨H,subset,rank⟩ := finite_hyperplane A half small
  refine ⟨H,rank,?_⟩
  intro z hz
  have mem := subset hz
  have many : m < (representatives A z).card := (mem_filter.mp mem).2
  have h := (Nat.floor_lt (by positivity : 0 ≤ b*(2:ℝ)^n/n)).mp many
  have lo := (div_lt_iff₀ np).mp h
  calc a*2^n ≤ b*2^n := by gcongr
       _ < _ := by linarith

theorem above_half {a : ℝ} (ha : 1/2<a) : ¬atScale a := by
  intro all
  obtain ⟨N,hN⟩ := eventually_atTop.mp all
  have lim : Tendsto (fun s : ℕ => (s:ℝ)/2^s) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have ev := lim.eventually_lt_const (show 0 < 2*a-1 by linarith)
  obtain ⟨s,hs,sep⟩ := (ev.and (eventually_ge_atTop N)).exists
  let n := 2^s+s
  have ok : n=2^s+s+0 := by simp [n]
  let A := Green51AddressPopularity.input s 0 ok
  have size := Green51AddressPopularity.input_card s 0 ok
  obtain ⟨H,rank,rich⟩ := hN n (sep.trans (Nat.le_add_left s (2^s))) A size.ge
  obtain ⟨z,hz,low⟩ := Green51AddressPopularity.witness s 0 ok H (b:=1) rank
  have positive := rich z hz
  have rn : (n:ℝ) = 2^s+s := by simp [n]
  have gap := (div_lt_iff₀ (by positivity : (0:ℝ)<2^s)).mp hs
  have left : (n:ℝ) < a*(2*2^s) := by rw [rn];linarith
  have lowR : (2*2^s:ℝ)*(representatives A z).card ≤ 2^n := by exact_mod_cast (by simpa [A] using low : 2*2^s*(representatives A z).card ≤ 2^n)
  have ag : 0 ≤ a := by linarith
  have scaled := mul_le_mul_of_nonneg_left lowR ag
  have comp := mul_le_mul_of_nonneg_right left.le (Nat.cast_nonneg (α:=ℝ) (representatives A z).card)
  nlinarith only [scaled,comp,positive]

theorem supremal : IsLUB {a : ℝ | atScale a} (1/2) := by
  constructor
  · intro a h
    exact le_of_not_gt fun x => above_half x h
  · intro a ha
    by_contra! small
    obtain ⟨b,ab,bh⟩ := exists_between small
    exact (not_le.mpr ab) (ha (below_half bh))

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.atScale
#print axioms Green51PopularHyperplanes.below_half
#print axioms Green51PopularHyperplanes.above_half
#print axioms Green51PopularHyperplanes.supremal
