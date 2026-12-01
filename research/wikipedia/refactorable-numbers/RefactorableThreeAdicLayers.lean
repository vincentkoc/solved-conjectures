import RefactorablePrimeFactorWeight

/-! Counts of roots with a specified 3-adic valuation. -/
namespace RefactorableNumber.SquareRootCount
open Finset

noncomputable def roots (Y : ℕ) : Finset ℕ := (Ioc 0 Y).filter fun a => (a^2).IsRefactorable
noncomputable def rootLayer (Y v : ℕ) : Finset ℕ :=
  (roots Y).filter fun a => a.factorization 3 = v

theorem layer_weight {a v : ℕ} (ha : 0 < a) (root : (a^2).IsRefactorable) (hv : a.factorization 3=v)
    {z : ℝ} (hz : 0 ≤ z) (small : z ≤ 1) :
    z^(2*v) ≤ factorWeight z (a/3^v) := by
  subst v
  have pos := Nat.ordCompl_pos 3 ha.ne'
  have cop := (Nat.coprime_ordCompl Nat.prime_three ha.ne').pow_left (a.factorization 3)
  have eq := simple_mul (pow_ne_zero _ (by decide : (3:ℕ)≠0)) pos.ne' cop
  rw [Nat.ordProj_mul_ordCompl_eq_self] at eq
  have sub : simpleFactors (a/3^(a.factorization 3)) ⊆ simpleFactors a := by
    rw [eq]
    exact subset_union_right
  rw [weight_apply z pos.ne']
  exact pow_le_pow_of_le_one hz small ((card_le_card sub).trans (simple_factor_budget root))

theorem layer_count {z : ℝ} (hz : 0 ≤ z) (small : z ≤ 1) (Y v : ℕ) :
    ((rootLayer Y v).card:ℝ)*z^(2*v) ≤ ∑ m ∈ Ioc 0 (Y/3^v), factorWeight z m := by
  classical
  let S := rootLayer Y v
  have prop {a : ℕ} (h : a∈S) : (0 < a ∧ a ≤ Y) ∧ (a^2).IsRefactorable ∧ a.factorization 3=v := by
    simpa only [S,rootLayer,roots,mem_filter,mem_Ioc,and_assoc] using h
  have divides {a : ℕ} (h : a∈S) : 3^v ∣ a := by
    rw [← (prop h).2.2]
    exact Nat.ordProj_dvd a 3
  let f := fun a : ℕ => a/3^v
  have inj : Set.InjOn f S := by
    intro a ha b hb eq
    change a/3^v=b/3^v at eq
    calc
      a = (a/3^v)*3^v := (Nat.div_mul_cancel (divides ha)).symm
      _ = (b/3^v)*3^v := congrArg (fun x : ℕ => x*3^v) eq
      _ = b := Nat.div_mul_cancel (divides hb)
  have sub : S.image f ⊆ Ioc 0 (Y/3^v) := by
    intro m hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    have hv := prop ha
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hv.1.1 (divides ha)) (by positivity),Nat.div_le_div_right hv.1.2⟩
  calc
    _ = ∑ _a ∈ S,z^(2*v) := by simp [S]
    _ ≤ ∑ a ∈ S,factorWeight z (f a) := sum_le_sum fun a ha =>
      layer_weight (prop ha).1.1 (prop ha).2.1 (prop ha).2.2 hz small
    _ = ∑ m ∈ S.image f, factorWeight z m := (sum_image (by exact inj)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun m _ _ => weight_nonneg hz m)

#print axioms RefactorableNumber.SquareRootCount.layer_weight
#print axioms RefactorableNumber.SquareRootCount.layer_count

end RefactorableNumber.SquareRootCount
