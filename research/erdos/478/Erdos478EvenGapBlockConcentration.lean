import Erdos478EvenGapBlockMoments

/-! A fixed bound for the weighted gap sample in every finite initial group
of blocks forces a prime event to have vanishing relative mass. -/
namespace Erdos478.EvenGapBlocks
open Finset RootMoments Filter Topology
open scoped Classical
noncomputable section

def totalSample (n p : ℕ) := ∑ i∈range n, sample i p
def expected (n : ℕ) := ∑ i∈range n, size i
def majorant (n : ℕ) : ℕ → ℝ := ∑ i∈range n, ∑ j∈range n,
  if i=j then blockUpper i else deviation i * deviation j

theorem expected_ge (n : ℕ) : (n:ℝ)≤expected n := by
  simpa [expected] using sum_le_sum (s:=range n) (f:=fun _ => (1:ℝ)) (g:=size) (fun i _ => (block_mass i).1)

theorem variance_bound (n p : ℕ) (pr : p.Prime) :
    (totalSample n p-expected n)^2 ≤ majorant n p := by
  have rep : totalSample n p-expected n = ∑ i∈range n, deviation i p := by
    simp [totalSample,expected,deviation,sum_sub_distrib]
  rw [rep,pow_two,sum_mul_sum]
  simp only [majorant,Finset.sum_apply]
  apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases eq : i=j
  · subst j
    simpa [pow_two] using block_square i p pr
  · simp [eq]

theorem variance_limit (A : PrimeAverage) (n : ℕ) :
    Tendsto (fun X => A.avg X (majorant n)) atTop (𝓝 (∑ i∈range n, blockLimit i)) := by
  have each (i j : ℕ) : Tendsto (fun X => A.avg X
      (if i=j then blockUpper i else deviation i*deviation j)) atTop (𝓝 (if i=j then blockLimit i else 0)) := by
    by_cases eq : i=j
    · simpa [eq] using block_mean A i
    · simpa [eq] using covariance A eq
  have eq : (∑ i∈range n, ∑ j∈range n, if i=j then blockLimit i else 0) = ∑ i∈range n, blockLimit i := by
    apply sum_congr rfl
    intro i hi
    simp [hi]
  rw [←eq]
  simp only [majorant,map_sum]
  exact tendsto_finsetSum (range n) (fun i _ => tendsto_finsetSum (range n) (fun j _ => each i j))

theorem rare_of_bounded_samples (A : PrimeAverage) (P : ℕ → Prop) (L : ℝ)
    (bounded : ∀ n, ∀ᶠ p : ℕ in atTop, p.Prime → P p → totalSample n p ≤ L) :
    Tendsto (fun X => A.avg X (fun p => if P p then (1:ℝ) else 0)) atTop (𝓝 0) := by
  let event := fun p => if P p then (1:ℝ) else 0
  change Tendsto (fun X => A.avg X event) atTop (𝓝 0)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun X => ha.trans_le (by
      simpa only [map_zero] using A.mono X (a:=0) (b:=event) (by intro p _; dsimp [event]; split <;> norm_num))
  · intro ε pos
    obtain ⟨n,hn⟩ := exists_nat_gt (max (2*L) (200/ε))
    have large := (le_max_left ..).trans_lt hn
    have npos := (div_pos (by norm_num : (0:ℝ)<200) pos).trans ((le_max_right ..).trans_lt hn)
    have nε : (200:ℝ)<n*ε := (div_lt_iff₀ pos).mp ((le_max_right ..).trans_lt hn)
    obtain ⟨B,hB⟩ := eventually_atTop.mp (bounded n)
    let tail := fun p => if B<p then event p else 0
    have he := A.finite_change (a:=event) (b:=tail) B (fun p h _ => by simp [tail,h])
    have lim : (∑ i∈range n, blockLimit i) ≤ 24*(n:ℝ) := by
      simpa [mul_comm] using sum_le_sum (s:=range n) (fun i _ => limit_le i)
    have upper := (variance_limit A n).eventually_lt_const (show (∑ i∈range n, blockLimit i)<25*n by linarith)
    filter_upwards [upper,he.eventually_lt_const (show (0:ℝ)<ε/2 by positivity)] with X hX hE
    have hm := A.mono X (a:=((n:ℝ)/2)^2 • tail) (b:=majorant n) (by
      intro p pr
      have v := variance_bound n p pr
      by_cases big : B<p
      · by_cases yes : P p
        · simp only [Pi.smul_apply,smul_eq_mul,tail,if_pos big,event,if_pos yes,mul_one]
          have hsmall := hB p big.le pr yes
          have small : (n:ℝ)/2 ≤ -(totalSample n p-expected n) := by linarith [expected_ge n]
          exact le_trans (by nlinarith [mul_self_le_mul_self (by positivity : 0≤(n:ℝ)/2) small]) v
        · simpa [tail,big,event,yes] using (sq_nonneg _).trans v
      · simpa [tail,big] using (sq_nonneg _).trans v)
    rw [map_smul,smul_eq_mul] at hm
    have small : A.avg X tail < ε/2 := by
      apply lt_of_mul_lt_mul_left (a:=(n:ℝ)^2)
      · nlinarith [hm.trans_lt hX,mul_lt_mul_of_pos_left nε npos]
      · positivity
    linarith

#print axioms variance_bound
#print axioms variance_limit
#print axioms rare_of_bounded_samples
end
end Erdos478.EvenGapBlocks
