import Green33BipartiteMixedEnergy

/-! Off-zero moments of the ordered difference counts of two finite sets. -/
namespace Green33BipartiteEnergy
open Finset Green33Multiplicity Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def variance (A : Finset G) : ℝ :=
  ∑ t∈univ.erase (0:G),((diffReps A t:ℝ)-2)^2

def discrepancy (I J : Finset G) : ℝ :=
  ∑ t∈univ.erase (0:G),((diffReps I t:ℝ)-(diffReps J t:ℝ))^2

omit [Fintype G] in
private theorem zero_count (A : Finset G) : diffReps A 0=A.card := by
  simp only [diffReps,sub_eq_zero,←diag_eq_filter,diag_card]

private theorem total_diff (A : Finset G) : (∑ t,(diffReps A t:ℝ))=(A.card:ℝ)^2 := by
  have count : (∑ t,(diffReps A t))=A.card^2 := by
    simpa only [diffReps,card_product,pow_two] using
      (sum_card_fiberwise_eq_card_filter (A ×ˢ A) univ (fun p=>p.1-p.2)).trans (by simp)
  exact_mod_cast count

private theorem same_energy (A : Finset G) :
    (∑ t,(diffReps A t:ℝ)^2)=∑ t,(reps A t:ℝ)^2 := by
  simpa only [sub_zero] using (centered_energy_eq A 0).symm

theorem off_mass (A : Finset G) : (∑ t∈univ.erase (0:G),(diffReps A t:ℝ))=
    (A.card:ℝ)^2-A.card := by
  have sum := sum_erase_add univ (fun t=>(diffReps A t:ℝ)) (mem_univ 0)
  rw [zero_count,total_diff] at sum
  linarith

theorem variance_eq (A : Finset G) :
    (∑ t,(reps A t:ℝ)^2)=5*(A.card:ℝ)^2-4*A.card-4*Fintype.card G+4+variance A := by
  have sq := sum_erase_add univ (fun t=>(diffReps A t:ℝ)^2) (mem_univ 0)
  rw [zero_count,same_energy] at sq
  have card : ((univ.erase (0:G)).card:ℝ)+1=Fintype.card G := by
    exact_mod_cast card_erase_add_one (mem_univ (0:G))
  have expand (t : G) : ((diffReps A t:ℝ)-2)^2=(diffReps A t:ℝ)^2-4*diffReps A t+4 := by ring
  simp only [variance,expand,sum_add_distrib,sum_sub_distrib,←mul_sum,off_mass,sum_const,nsmul_eq_mul]
  linarith only [sq,card]

theorem polarized (I J : Finset G) :
    2*(∑ t,(mixed I J t:ℝ)^2)+discrepancy I J =
      2*(I.card:ℝ)*J.card+(∑ t,(reps I t:ℝ)^2)-(I.card:ℝ)^2+
        (∑ t,(reps J t:ℝ)^2)-(J.card:ℝ)^2 := by
  have cross : (∑ t,(diffReps I t:ℝ)*diffReps J t)=∑ t,(mixed I J t:ℝ)^2 := by
    exact_mod_cast mixed_energy I J
  have all := sum_erase_add univ (fun t=>((diffReps I t:ℝ)-(diffReps J t:ℝ))^2) (mem_univ 0)
  change discrepancy I J+((diffReps I 0:ℝ)-(diffReps J 0:ℝ))^2=_ at all
  have expand (t : G) : ((diffReps I t:ℝ)-(diffReps J t:ℝ))^2=
      (diffReps I t:ℝ)^2-2*((diffReps I t:ℝ)*diffReps J t)+(diffReps J t:ℝ)^2 := by ring
  simp only [zero_count,expand,sum_add_distrib,sum_sub_distrib,←mul_sum,cross,same_energy] at all
  linarith only [all]

/-- Integrality makes the squared discrepancy dominate the absolute difference
of the two off-zero masses. -/
theorem imbalance (I J : Finset G) :
    |(I.card:ℝ)-J.card| *((I.card:ℝ)+J.card-1)≤discrepancy I J := by
  have one (a b : ℕ) : (a:ℝ)-b≤((a:ℝ)-b)^2 := by
    by_cases low : a≤b
    · exact (sub_nonpos.mpr (by exact_mod_cast low)).trans (sq_nonneg _)
    · have gap : (b:ℝ)+1≤a := by exact_mod_cast (show b+1≤a by omega)
      nlinarith only [mul_nonneg (by linarith only [gap] : 0≤(a:ℝ)-b) (by linarith only [gap] : 0≤(a:ℝ)-b-1)]
  have bounds (A B : Finset G) : (A.card:ℝ)^2-A.card-((B.card:ℝ)^2-B.card)≤discrepancy A B := by
    have h := sum_le_sum (s:=univ.erase (0:G)) (fun t _ => one (diffReps A t) (diffReps B t))
    simpa only [sum_sub_distrib,off_mass,discrepancy] using h
  by_cases pos : (J.card:ℝ)≤I.card
  · rw [abs_of_nonneg (sub_nonneg.mpr pos)]
    linarith only [bounds I J]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge pos))]
    have b := bounds J I
    have swap : discrepancy J I=discrepancy I J := by
      unfold discrepancy
      apply sum_congr rfl;intro t _;ring
    rw [swap] at b
    linarith only [b]

#print axioms off_mass
#print axioms variance_eq
#print axioms polarized
#print axioms imbalance
end Green33BipartiteEnergy
