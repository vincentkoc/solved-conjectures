import CunninghamPrimeMomentTransfer

/-! A bounded per-site error relates each root cutoff to the full count
of distinct prime divisors, or to the count private to that orbit site. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Topology Real PrivateFactors
open scoped Classical
noncomputable section

def factorCount (exclusive : Bool) (H : ℕ) (b : Bool) (i p : ℕ) : ℝ :=
  if exclusive then (privatePrimes p H b i).card else (site b p i).primeFactors.card

theorem factor_range (exclusive b : Bool) (H y C : ℕ) {p i : ℕ} (pp : p.Prime) (hi : i∈Icc 1 H)
    (hy : 1<y) (size : site b p i≤y^C) :
    0≤factorCount exclusive H b i p-siteScore H y b i p ∧
    factorCount exclusive H b i p-siteScore H y b i p≤C+(cutoff H+3:ℕ) := by
  obtain ⟨lo,up⟩ := site_sandwich H y C b pp hi hy size
  have le : ((privatePrimes p H b i).card:ℝ)≤(site b p i).primeFactors.card :=
    by
      apply Nat.cast_le.mpr (card_le_card ?_)
      intro q hq
      simp only [privatePrimes,mem_filter] at hq
      exact hq.1
  cases exclusive <;> simp only [factorCount,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith

theorem orbit_root_size (H : ℕ) {h : ℕ} (hp : 0<h) :
    ∀ᶠ x : ℕ in atTop,1<rootCut h x ∧ ∀ p∈x.primesLE,∀ b : Bool,∀ i≤H,
      site b p i≤(rootCut h x)^(H+(2*h+1)) := by
  filter_upwards [rootCut_size hp] with x size
  refine ⟨size.1,?_⟩
  intro p mem b i ih
  obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp mem
  have eq := term_affine b pr.pos i
  change (site b p i:ℤ)=_ at eq
  have one : 1≤(2:ℤ)^i := one_le_pow₀ (by decide)
  have up : (site b p i:ℤ)≤(2:ℤ)^i*(p+1) := by cases b <;> simp [intercept] at eq <;> linarith
  have bound : site b p i≤2^i*(p+1) := by exact_mod_cast up
  rw [pow_add]
  apply bound.trans (Nat.mul_le_mul _ ((Nat.add_le_add_right px 1).trans size.2.2))
  exact (Nat.pow_le_pow_right (by decide) ih).trans (Nat.pow_le_pow_left size.1 _)

def projection {ι : Type*} [Fintype ι] (a : ι→ℝ) (b exclusive : ι→Bool) (i : ι→ℕ) (H x p : ℕ) :=
  ∑ j,a j*(factorCount (exclusive j) H (b j) (i j) p-loglogN x)

theorem projection_approximation {ι : Type*} [Fintype ι] (a : ι→ℝ) (b exclusive : ι→Bool)
    (i : ι→ℕ) (H : ℕ) {h : ℕ} (hi : ∀ j,i j∈Icc 1 H) (hp : 0<h) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ x : ℕ in atTop,∀ p∈x.primesLE,
      |projection a b exclusive i H x p-truncated a b i H h x p|≤C := by
  obtain ⟨K,kn,mass_close⟩ := root_mass H hp
  let N := H+(2*h+1)
  let B : ℝ := (N:ℝ)+(cutoff H+3:ℕ)+K
  refine ⟨(∑ j,|a j|)*B,mul_nonneg (sum_nonneg fun j _ => abs_nonneg _) (by dsimp [B];positivity),?_⟩
  filter_upwards [orbit_root_size H hp,mass_close] with x size massBound
  intro p mem
  unfold projection truncated
  rw [←sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j _
  obtain ⟨lo,up⟩ := factor_range (exclusive j) (b j) H _ N (Nat.mem_primesLE.mp mem).2 (hi j)
    size.1 (size.2 p mem _ _ (mem_Icc.mp (hi j)).2)
  rw [←mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have e := abs_le.mp massBound
  apply abs_le.mpr
  dsimp [B]
  constructor <;> linarith

#print axioms factor_range
#print axioms orbit_root_size
#print axioms projection_approximation
end
end CunninghamChain.OrbitMoments
