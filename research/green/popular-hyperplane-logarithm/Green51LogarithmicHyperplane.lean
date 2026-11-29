import Green51CircuitPopularityBudget

/-! # A logarithmic correction to the optimal half-density hyperplane threshold -/

open scoped Pointwise

open Finset Filter Green50Downsets Green53ParityThreshold Green51PopularLayers Module
open scoped Classical Topology
namespace Green51PopularHyperplanes

theorem log_budget {n : ℕ} (hn : 32≤n) :
    let L := n+1-Nat.log 2 n
    0<L ∧ (n+1)*(L+2*2^(n-L))≤3*L^2 := by
  let s := Nat.log 2 n
  let L := n+1-s
  have five : 5≤ s := (show 5=Nat.log 2 32 by decide) ▸ Nat.log_mono_right hn
  have grow (j : ℕ) (hj : 5≤j) : 5*j≤2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have powle : 2^s≤n := Nat.pow_log_le_self _ (by omega)
  have small := (grow s five).trans powle
  have big : 4*(n+1)≤5*L := by dsimp [L]; omega
  have rel : n-L+1=s := by dsimp [L]; omega
  have half : 2*2^(n-L)≤n := by
    calc _ = 2^(n-L+1) := by rw [pow_succ]; ring
         _ = 2^s := by rw [rel]
         _ ≤ _ := powle
  have a : 4*(L+2*2^(n-L)) ≤ 9*L := by omega
  have product := Nat.mul_le_mul big a
  change 0<L ∧ _
  exact ⟨by omega,by nlinarith only [product,Nat.zero_le (L^2)]⟩

theorem logarithmic_hyperplane {n m : ℕ} (hn : 32≤n) (A : Finset (Cube n)) (half : 2^n≤2*A.card)
    (small : 2*m*(n+1-Nat.log 2 n)<2^n) :
    ∃ H : Submodule F (Cube n), (H : Set (Cube n))⊆↑(frequent A m) ∧ n≤finrank F H+1 :=
  effective_denominator A half (log_budget hn).1 small (log_budget hn).2

theorem endpoint : atScale (1/2) := by
  filter_upwards [eventually_ge_atTop 32] with n hn
  intro A half
  have np : 0<n := by omega
  let m := (2^n)/(2*n)
  have cap : (2*n)*m≤2^n := Nat.mul_div_le _ _
  have ln : 1<Nat.log 2 n := by
    have h := Nat.log_mono_right (b:=2) hn
    change 5≤_ at h
    omega
  have Lsmall : n+1-Nat.log 2 n<n := by omega
  have small : 2*m*(n+1-Nat.log 2 n)<2^n := by
    by_cases zero : m=0
    · rw [zero];simp
    have t := Nat.mul_lt_mul_of_pos_left Lsmall (show 0<2*m by omega)
    nlinarith only [t,cap]
  obtain ⟨H,sub,rank⟩ := logarithmic_hyperplane hn A half small
  refine ⟨H,rank,?_⟩
  intro z hz
  have h : m < (representatives A z).card := (mem_filter.mp (sub hz)).2
  have lo : 2^n < (representatives A z).card*(2*n) := (Nat.div_lt_iff_lt_mul (by omega)).mp h
  have real : (2:ℝ)^n < (representatives A z).card*(2*(n:ℝ)) := by exact_mod_cast lo
  linarith

theorem scale_iff (a : ℝ) : atScale a ↔ a≤1/2 :=
  ⟨fun h => le_of_not_gt fun ha => above_half ha h,fun h => h.lt_or_eq.elim below_half (fun eq => eq.symm ▸ endpoint)⟩

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.log_budget
#print axioms Green51PopularHyperplanes.logarithmic_hyperplane
#print axioms Green51PopularHyperplanes.endpoint
#print axioms Green51PopularHyperplanes.scale_iff
