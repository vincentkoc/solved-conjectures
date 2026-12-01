import Erdos34VanishingProductDensity
import Erdos34IdentityProductTable
import Erdos34PermutationStability

/-! On the literal Erdős 34 predicate, quadratic density of distinct sums
forces mean squared displacement from the identity to tend to infinity. -/

open Filter Erdos34 Erdos34VanishingProductDensity Erdos34IdentityProductTable
  Erdos34MeanSquareDisorder Erdos34PrefixExcessEnergy Erdos34WeightedProductValues
open scoped Topology

namespace Erdos34DensityDisplacement

theorem identity_sparse (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ((consecutiveSums n (Equiv.refl _)).card:ℝ) ≤ ε*n^2 := by
  have h := sparse (ε/16) (by positivity)
  have scale : Tendsto (fun n : ℕ => 2*n+2) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  filter_upwards [scale.eventually h,eventually_ge_atTop (1:ℕ)] with n hn hn1
  have num : (2*(n:ℝ)+2)^2 ≤ (4*(n:ℝ))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have : (1:ℝ)≤n := by exact_mod_cast hn1
    linarith
  change ((table (2*n+2)).card:ℝ) ≤ ε/16*((2*n+2:ℕ):ℝ)^2 at hn
  push_cast at hn
  exact (show ((consecutiveSums n (Equiv.refl _)).card:ℝ) ≤ (table (2*n+2)).card by
    exact_mod_cast identity_bound n).trans (hn.trans
      ((mul_le_mul_of_nonneg_left num (by positivity : 0≤ε/16)).trans_eq (by ring)))

theorem bounded_displacement (ε C : ℝ) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Equiv.Perm (Fin n), (energy p:ℝ) ≤ C*n →
      ((consecutiveSums n p).card:ℝ) ≤ ε*n^2 := by
  let H := ⌈C/ε⌉₊
  have Ch : C ≤ ((H:ℝ)+1)*ε := by
    have h := (div_le_iff₀ he).mp (Nat.le_ceil (C/ε))
    change C ≤ (H:ℝ)*ε at h
    linarith
  let a := 2*(H:ℝ)+1
  have ha : 0<a := by dsimp [a]; positivity
  filter_upwards [identity_sparse (ε/(2*a)) (by positivity)] with n hn
  intro p hp
  let E := (exceptional p H).card
  have costs : 2*((H:ℝ)+1)*E ≤ (energy p:ℝ) := by exact_mod_cast budget p H
  have ceiling : (E:ℝ) ≤ ε/2*n := by
    apply le_of_mul_le_mul_left (a:=2*((H:ℝ)+1)) _ (by positivity)
    calc
      _ ≤ _ := costs.trans hp
      _ ≤ (((H:ℝ)+1)*ε)*n := mul_le_mul_of_nonneg_right Ch (by positivity)
      _ = _ := by ring
  have f : ((consecutiveSums n p).card:ℝ) ≤
      ((consecutiveSums n (Equiv.refl _)).card:ℝ)*a+(E:ℝ)*n := by dsimp [a,E]; exact_mod_cast (two_way p H).1
  have one := mul_le_mul_of_nonneg_right hn ha.le
  have two := mul_le_mul_of_nonneg_right ceiling (by positivity : 0≤(n:ℝ))
  have eq : ε/(2*a)*(n:ℝ)^2*a = ε/2*n^2 := by field_simp
  rw [eq] at one
  nlinarith only [f,one,two]

theorem dense_requires_displacement (δ C : ℝ) (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Equiv.Perm (Fin n),
      δ*n^2 ≤ ((consecutiveSums n p).card:ℝ) → C*n < (energy p:ℝ) := by
  filter_upwards [bounded_displacement (δ/2) C (by positivity),
    eventually_ge_atTop (1:ℕ)] with n h hn
  intro p hp
  by_contra! small
  have a := h p small
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  nlinarith only [a,hp,mul_pos hd (sq_pos_of_pos pos)]

theorem diverges {δ : ℝ} (hd : 0<δ) (p : ∀ n,Equiv.Perm (Fin n))
    (dense : ∀ᶠ n : ℕ in atTop,δ*n^2≤((consecutiveSums n (p n)).card:ℝ)) :
    Tendsto (fun n : ℕ => (energy (p n):ℝ)/n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [dense_requires_displacement δ (max C 0) hd,dense,
    eventually_ge_atTop (1:ℕ)] with n h hn pos
  apply (le_div_iff₀ (by exact_mod_cast pos : 0<(n:ℝ))).mpr
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans (h _ hn).le

end Erdos34DensityDisplacement
