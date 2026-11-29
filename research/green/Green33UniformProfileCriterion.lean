import Green33HallProfileDiscount

/-! Exact criterion for the uniform profile to minimize the total weight
under the ordered pair capacities. Strictness supplies one pair and its reverse
in every row. Additional ordered pairs give quantitative slack. -/
namespace Green33CycleProfiles
open Finset
variable {I Z : Type*} [Fintype I] [DecidableEq I]

theorem cheaper_of_no_cycles {R : Z → Finset (I × I)}
    (strict : ∀ z, ∃ a b, a≠b ∧ (a,b)∈R z ∧ (b,a)∈R z)
    (noCycles : ¬ HasCycles R) : ∃ w : I → ℝ, Feasible R w ∧ ∑ i,w i < (Fintype.card I:ℝ) := by
  classical
  obtain ⟨t,w,low,positive,products,cheap⟩ := discount noCycles
  have tpos : 0≤t := by linarith
  refine ⟨w,⟨fun i=>tpos.trans (positive i),?_⟩,cheap⟩
  intro z
  obtain ⟨a,b,ne,ab,ba⟩ := strict z
  have neq : (a,b) ≠ (b,a) := fun h=>ne (congrArg Prod.fst h)
  let P : Finset (I × I) := {(a,b),(b,a)}
  have sub : P ⊆ R z := by simpa only [P,insert_subset_iff,singleton_subset_iff] using And.intro ab ba
  by_cases eq : R z=P
  · have product := products a b ⟨ne,z,eq⟩
    rw [eq,show P={(a,b),(b,a)} from rfl,sum_pair neq]
    dsimp only
    linarith only [product,mul_comm (w a) (w b)]
  have more := card_lt_card (ssubset_of_subset_of_ne sub (Ne.symm eq))
  have count : 3≤(R z).card := by
    simpa only [P,card_pair neq,Nat.succ_le_iff] using more
  have cap : (R z).card*(t*t) ≤ ∑ p∈R z,w p.1*w p.2 := by
    have sums := sum_le_sum (s:=R z) (fun p _ =>
      mul_le_mul (positive p.1) (positive p.2) tpos (tpos.trans (positive _)))
    simpa only [sum_const,nsmul_eq_mul] using sums
  have many : (3:ℝ) ≤ (R z).card := by exact_mod_cast count
  have square := mul_self_le_mul_self (by norm_num : (0:ℝ)≤7/8) low
  nlinarith only [cap,mul_le_mul_of_nonneg_right many (mul_nonneg tpos tpos),square]

theorem optimum_iff_cycles {R : Z → Finset (I × I)}
    (strict : ∀ z, ∃ a b, a≠b ∧ (a,b)∈R z ∧ (b,a)∈R z) :
    (∀ w:I→ℝ, Feasible R w → (Fintype.card I:ℝ) ≤ ∑ i,w i) ↔ HasCycles R := by
  constructor
  · intro minimum
    by_contra noCycles
    obtain ⟨w,fit,cheap⟩ := cheaper_of_no_cycles strict noCycles
    exact (not_lt_of_ge (minimum w fit)) cheap
  exact cycle_minimum

#print axioms cheaper_of_no_cycles
#print axioms optimum_iff_cycles
end Green33CycleProfiles
