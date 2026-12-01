import Erdos478PolynomialProfileMoments

/-! An energy budget controls the number of large fiber sizes which the
separating polynomial must annihilate, even for two different maps. -/
namespace Erdos478.ProfileRecovery
open Finset
open scoped Classical

def profileEnergy {α : Type*} (S : Finset α) (m : α → ℕ) := ∑ x∈S,m x*(m x-1)

theorem grouped_natural {α : Type*} (S : Finset α) (m : α → ℕ) (D : Finset ℕ)
    (covers : ∀ x∈S,m x∈D) (g : ℕ → ℕ) : ∑ j∈D,frequency S m j*g j=∑ x∈S,g (m x) := by
  exact_mod_cast grouped_sum S m D covers (fun j ↦ (g j:ℝ))

theorem frequency_pos {α : Type*} {S : Finset α} {m : α → ℕ} {j : ℕ} (mem : j∈S.image m) :
    0<frequency S m j := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem large_atom_budget {α β : Type*} (S : Finset α) (m : α → ℕ) (T : Finset β) (n : β → ℕ) (a s : ℕ) :
    let D := S.image m∪T.image n
    ((D.filter (fun j ↦ a+s^2<j)).card)*s^4≤profileEnergy S m+profileEnergy T n := by
  let D := S.image m∪T.image n
  let H := D.filter (fun j ↦ a+s^2<j)
  have sc (x) (hx : x∈S) : m x∈D := mem_union_left _ (mem_image_of_mem _ hx)
  have tc (x) (hx : x∈T) : n x∈D := mem_union_right _ (mem_image_of_mem _ hx)
  let f (j : ℕ) := (frequency S m j+frequency T n j)*(j*(j-1))
  have total : ∑ j∈D,f j=profileEnergy S m+profileEnergy T n := by
    simp only [f,add_mul,sum_add_distrib]
    rw [grouped_natural S m D sc (fun j ↦ j*(j-1)),grouped_natural T n D tc (fun j ↦ j*(j-1))]
    rfl
  have big (j : ℕ) (hj : j∈H) : s^4≤f j := by
    obtain ⟨hit,larger⟩ := mem_filter.mp hj
    have many : 1≤frequency S m j+frequency T n j := by
      rcases mem_union.mp hit with h|h
      · have := frequency_pos h;omega
      · have := frequency_pos h;omega
    have low : s^2≤j-1 := by omega
    calc
      s^4 = s^2*s^2 := by ring
      _ ≤ j*(j-1) := Nat.mul_le_mul (by omega) low
      _ ≤ f j := Nat.le_mul_of_pos_left _ many
  change H.card*s^4≤_
  calc
    _ = ∑ _j∈H,s^4 := by simp
    _ ≤ ∑ j∈H,f j := sum_le_sum big
    _ ≤ ∑ j∈D,f j := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := total

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.profileEnergy
#print axioms Erdos478.ProfileRecovery.grouped_natural
#print axioms Erdos478.ProfileRecovery.frequency_pos
#print axioms Erdos478.ProfileRecovery.large_atom_budget
