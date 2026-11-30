import Erdos478BoundedPolynomialCoordinates
import Erdos478MultiplicativeNormHeight

/-! Polynomial values have house at most linear in coefficient height, uniformly for a fixed tuple of inputs. -/
namespace Erdos478.PolynomialErasures
open NumberField Finset
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem linear_house {s H : ℕ} (x : Fin s → K) (a : Fin s → ℤ) (small : ∀ i,(a i).natAbs≤H) :
    house (∑ i,(a i:K)*x i)≤(H:ℝ)*∑ i,house (x i) := by
  rw [mul_sum]
  apply (house_sum_le_sum_house _ _).trans
  apply sum_le_sum
  intro i _
  apply (house_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (house_nonneg _)
  rw [house_intCast,←Int.natCast_natAbs]
  exact_mod_cast small i

theorem coordinate_house_bound {s d : ℕ} (x : Fin s → 𝓞 K) :
    ∃ C : ℕ,0<C ∧ ∀ (a : Fin (d+1) → ℤ) (H : ℕ), (∀ i,(a i).natAbs≤H) →
      ∀ i,house (coordinateValue a (x i) : K)≤(C:ℝ)*H := by
  classical
  let M (i : Fin s) := ∑ j : Fin (d+1),house ((x i:K)^j.val)
  let C := univ.sup (fun i => ⌈M i⌉₊)+1
  refine ⟨C,by dsimp [C];omega,?_⟩
  intro a H small i
  have lim : M i≤C := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (Nat.le.step (le_sup (f:=fun j => ⌈M j⌉₊) (mem_univ i)))
  rw [mul_comm (C:ℝ)]
  exact (linear_house (fun j : Fin (d+1) => (x i:K)^j.val) a small).trans
    (mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg _))

#print axioms linear_house
#print axioms coordinate_house_bound
end
end Erdos478.PolynomialErasures
