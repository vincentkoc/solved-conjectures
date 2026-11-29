import Green51LogarithmicHyperplane

/-! # The exact second-order logarithmic coefficient for a half-density hyperplane -/

open scoped Pointwise

open Finset Filter Green50Downsets Green53ParityThreshold Green51PopularLayers Module
open scoped Classical
namespace Green51PopularHyperplanes

def logScale (b : ℝ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Cube n), 2^n≤2*A.card →
    ∃ H : Submodule F (Cube n), n≤finrank F H+1 ∧ ∀ z∈H,
       (2:ℝ)^n < 2*((n:ℝ)-b*(Nat.log 2 n:ℕ))*(representatives A z).card

theorem integer_guarantee {n : ℕ} (hn : 32≤n) (A : Finset (Cube n)) (half : 2^n≤2*A.card) :
    ∃ H : Submodule F (Cube n), n≤finrank F H+1 ∧ ∀ z∈H,
       2^n ≤ 2*(n+1-Nat.log 2 n)*(representatives A z).card := by
  let L := n+1-Nat.log 2 n
  have lp : 0<L := (log_budget hn).1
  let m := (2^n-1)/(2*L)
  have pos : 0<2^n := Nat.pow_pos (by decide : 0<2)
  have cap : m*(2*L)≤2^n-1 := Nat.div_mul_le_self _ _
  have small : 2*m*L<2^n := by
    rw [show 2*m*L=m*(2*L) by ring];omega
  obtain ⟨H,sub,rank⟩ := logarithmic_hyperplane hn A half small
  refine ⟨H,rank,?_⟩
  intro z hz
  have h : m<(representatives A z).card := (mem_filter.mp (sub hz)).2
  have t := (Nat.div_lt_iff_lt_mul (by omega : 0<2*L)).mp h
  change 2^n≤2*L*(representatives A z).card
  rw [Nat.mul_comm (2*L)]
  omega

theorem below_log {b : ℝ} (hb : b<1) : logScale b := by
  have gap : 0<1-b := by linarith
  obtain ⟨s,hs⟩ := exists_nat_gt (1/(1-b))
  filter_upwards [eventually_ge_atTop 32,eventually_ge_atTop (2^s)] with n hn lower
  intro A half
  have lg : s≤Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 lower
  have ls : (1:ℝ)<(Nat.log 2 n:ℝ)*(1-b) := (div_lt_iff₀ gap).mp (hs.trans_le (by exact_mod_cast lg))
  have logle : Nat.log 2 n≤n+1 := (Nat.log_le_self _ _).trans (Nat.le_succ _)
  obtain ⟨H,rank,rich⟩ := integer_guarantee hn A half
  refine ⟨H,rank,?_⟩
  intro z hz
  have h := rich z hz
  have rr : 0<(representatives A z).card := by
    by_contra! zero
    have := Nat.eq_zero_of_le_zero zero
    rw [this,mul_zero] at h
    exact (Nat.not_lt_of_ge h) (Nat.pow_pos (by decide : 0<2))
  have real : (2:ℝ)^n ≤ 2*((n+1-Nat.log 2 n:ℕ):ℝ)*(representatives A z).card := by exact_mod_cast h
  rw [Nat.cast_sub logle,Nat.cast_add,Nat.cast_one] at real
  apply real.trans_lt
  apply mul_lt_mul_of_pos_right _ (by exact_mod_cast rr)
  linarith only [ls]

theorem address_log (s : ℕ) : Nat.log 2 (2^s+s)=s := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]; have := Nat.lt_two_pow_self (n:=s); omega

theorem excludes_log {b : ℝ} (hb : 1≤b) : ¬logScale b := by
  intro all
  obtain ⟨s,hs⟩ := eventually_atTop.mp all
  let n := 2^s+s
  have ok : n=2^s+s+0 := by simp [n]
  let A := Green51AddressPopularity.input s 0 ok
  have size := Green51AddressPopularity.input_card s 0 ok
  obtain ⟨H,rank,good⟩ := hs n (Nat.le_add_left _ _) A size.ge
  obtain ⟨z,hz,small⟩ := Green51AddressPopularity.witness s 0 ok H (b:=1) rank
  have cap : (2*(2:ℝ)^s)*(representatives A z).card ≤ 2^n := by
    exact_mod_cast (by simpa [A] using small : 2*2^s*(representatives A z).card ≤ 2^n)
  have large := good z hz
  have eq : (n:ℝ)=2^s+s := by simp [n]
  have lg : Nat.log 2 n=s := address_log s
  rw [lg,eq] at large
  have bs : (s:ℝ)≤b*s := le_mul_of_one_le_left (by positivity) hb
  have bound : 2*((2:ℝ)^s+s-b*s)≤2*2^s := by linarith only [bs]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)).trans cap)) large

theorem log_criterion (b : ℝ) : logScale b ↔ b<1 :=
  ⟨fun h => lt_of_not_ge fun hb => excludes_log hb h,below_log⟩

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.logScale
#print axioms Green51PopularHyperplanes.integer_guarantee
#print axioms Green51PopularHyperplanes.below_log
#print axioms Green51PopularHyperplanes.address_log
#print axioms Green51PopularHyperplanes.excludes_log
#print axioms Green51PopularHyperplanes.log_criterion
