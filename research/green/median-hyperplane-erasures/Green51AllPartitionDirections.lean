import Green51BalancedPopulationMeans
import Green51BalancedDirectionDeviations

/-! # Uniform control of all nonzero representation counts across balanced parts -/

open scoped Pointwise

open Finset Real Green50Downsets Green51ColouredSubbases Green51PopularLayers Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51PartitionConcentration

def has_error {n L : ℕ} (A : Finset (Cube n)) (C : Fin L → Finset (Cube n)) (r : ℝ) : Prop :=
  ∃ i z,z≠0 ∧ r ≤ |(L:ℝ)^2*((representatives (C i) z).card:ℝ)-(representatives A z).card|

theorem simultaneous_deviations {n L : ℕ} (A : Finset (Cube n)) (C : Fin L → Finset A)
    (hl : 2 ≤ L) (fits : 2*L ≤ A.card) (sizes : ∀ i,(C i).card=balanced_quota A.card L i)
    (v u : ℝ) (vp : 0 ≤ v) (small : v ≤ 1/2) :
    perm_fraction A (fun g => has_error A (fun i => relabel_cell A g (C i)) (3*L+2*(L:ℝ)^2*u)) ≤
      (L:ℝ)*(2:ℝ)^n*((A.card+1:ℝ)*2)*exp (4*v^2*(2:ℝ)^n/(L:ℝ)^2-v*u) := by
  classical
  let I := (univ : Finset (Fin L)) ×ˢ (univ.erase (0:Cube n))
  let P := fun h : Fin L × Cube n => fun g : Equiv.Perm A =>
    3*(L:ℝ)+2*(L:ℝ)^2*u ≤ |(L:ℝ)^2*((representatives (relabel_cell A g (C h.1)) h.2).card:ℝ)-
      (representatives A h.2).card|
  let B := (A.card+1:ℝ)*2*exp (4*v^2*(2:ℝ)^n/(L:ℝ)^2-v*u)
  have lp : 0 < L := by omega
  have lr : 0 < (L:ℝ) := by exact_mod_cast lp
  have single (h) (hh : h∈I) : perm_fraction A (P h) ≤ B := by
    have nz := (mem_erase.mp (mem_product.mp hh).2).1
    have quota := quota_probability hl fits h.1
    let p : ℝ := (C h.1).card/A.card
    let r : ℝ := (representatives A h.2).card
    have rs : r ≤ A.card := by dsimp only [r];exact_mod_cast (card_filter_le .. : (representatives A h.2).card ≤ A.card)
    have almost : |(L:ℝ)^2*p^2*r-r| ≤ 3*L := by
      dsimp [p]
      rw [sizes h.1]
      exact quota_rounding_error lp (by omega) h.1 (by dsimp [r];positivity) rs
    have mass : p^2*r ≤ 4*(2:ℝ)^n/(L:ℝ)^2 := by
      dsimp [p,r];rw [sizes h.1];exact quota_pair_mass A lp (by omega) _ _
    have tail := balanced_direction_deviation A (C h.1) h.2 nz (by rw [sizes];exact quota.1)
      (by rw [sizes];exact quota.2.1) v u vp small
    refine (fraction_mono A (P:=P h) (Q:=fun g => 2*u ≤ |((representatives (relabel_cell A g (C h.1)) h.2).card:ℝ)-p^2*r|)
      (fun g bad => large_rescaled_deviation lr almost bad)).trans (tail.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have cmp := mul_le_mul_of_nonneg_left mass (sq_nonneg v)
    change v^2*p^2*r-v*u ≤ 4*v^2*(2:ℝ)^n/(L:ℝ)^2-v*u
    calc _ = v^2*(p^2*r)-v*u := by ring
         _ ≤ v^2*(4*(2:ℝ)^n/(L:ℝ)^2)-v*u := sub_le_sub_right cmp _
         _ = _ := by ring
  have detect (g : Equiv.Perm A)
      (h : has_error A (fun i => relabel_cell A g (C i)) (3*L+2*(L:ℝ)^2*u)) : ∃ j∈I,P j g := by
    obtain ⟨i,z,nz,bad⟩ := h
    exact ⟨(i,z),mem_product.mpr ⟨mem_univ _,mem_erase.mpr ⟨nz,mem_univ _⟩⟩,bad⟩
  have cnt : I.card ≤ L*2^n := by
    simpa [I,Cube] using Nat.mul_le_mul_left L (card_le_univ (univ.erase (0:Cube n)))
  calc _ ≤ perm_fraction A (fun g => ∃ j∈I,P j g) := fraction_mono A detect
       _ ≤ ∑ j∈I,perm_fraction A (P j) := fraction_union A I P
       _ ≤ ∑ _j∈I,B := sum_le_sum single
       _ = (I.card:ℝ)*B := by simp
       _ ≤ ((L:ℝ)*(2:ℝ)^n)*B := by gcongr;exact_mod_cast cnt
       _ = _ := by dsimp [B];ring

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.has_error
#print axioms Green51PartitionConcentration.simultaneous_deviations
