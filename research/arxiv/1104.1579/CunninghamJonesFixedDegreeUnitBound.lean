import CunninghamJonesOrdinaryUnitEquation

/-! At fixed degree, an explicit bound for the number of exceptional Jones
parameters, with the published S-unit estimate supplied as a hypothesis. -/
namespace CunninghamChain.JonesUnitEquations
open Finset Filter
open scoped Classical
noncomputable section

def fixedDegreeBound (j : ℕ) := j*2^j*evertseBound j (3*j.factorial)

theorem evertse_mono {n m s z : ℕ} (nm : n ≤ m) (mm : 0 < m) (sz : s ≤ z) :
    evertseBound n s ≤ evertseBound m z := by
  unfold evertseBound
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nm 2)) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (by decide) (pow_pos mm _))
      (Nat.mul_le_mul (Nat.pow_le_pow_left nm 3) sz))

theorem fixed_degree_exception_bound {j : ℕ} (hj : 0 < j) (input : EvertseInput (Tower j)) :
    (exceptions j).Finite ∧ (exceptions j).ncard ≤ fixedDegreeBound j := by
  let C:=evertseBound j (3*j.factorial)
  have sel (d : ℕ) (u : Finset (Node j)) : ∃ S : Finset (Node j→Tower j),
      S.card ≤ C ∧ (d < j → u⊆fixedSample j d → u.Nonempty →
        ∀ v,equation (fixedSample j d) u v → v∈S) := by
    by_cases eligible : d < j ∧ u⊆fixedSample j d ∧ u.Nonempty
    · obtain ⟨hd,us,ne⟩:=eligible
      obtain ⟨S,sc,cv⟩:=extend_equation_bank input (fixedSample j d) u us ne
      have nc : u.card ≤ j := by
        have h:=card_le_card us
        rw [fixedSample,dif_pos ⟨hj,hd⟩,sample_size] at h
        omega
      exact ⟨S,sc.trans (evertse_mono nc hj ((place_count_le _).trans
        (Nat.mul_le_mul_left _ (tower_degree_le hj)))),fun _ _ _=>cv⟩
    · refine ⟨∅,by simp,fun hd us ne=>?_⟩
      exact (eligible ⟨hd,us,ne⟩).elim
  choose sols card cv using sel
  exact count_from_equations hj sols (fun d hd u=>cv d u hd) (fun d _ u _=>card d u)

theorem fixed_degree_eventual {j : ℕ} (hj : 2 ≤ j) (input : EvertseInput (Tower j)) :
    ∀ᶠ t in Filter.atTop,Odd t → Irreducible ((jonesSumPolynomial (jonesConstant t) j).map
      (Int.castRingHom ℚ)) := by
  have fin:=(fixed_degree_exception_bound (by omega : 0 < j) input).1
  obtain ⟨b,hb⟩:=fin.bddAbove
  filter_upwards [Filter.eventually_gt_atTop b,Filter.eventually_gt_atTop j,Filter.eventually_ge_atTop 3] with t free lt ge
  intro odd
  by_contra red
  exact (Nat.not_le_of_lt free) (hb (show t ∈ exceptions j from ⟨odd,ge,Nat.ne_of_lt lt,red⟩))

#print axioms fixed_degree_exception_bound
#print axioms fixed_degree_eventual
end
end CunninghamChain.JonesUnitEquations
