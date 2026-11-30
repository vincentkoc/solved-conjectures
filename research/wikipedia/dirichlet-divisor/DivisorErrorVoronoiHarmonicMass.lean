import FormalConjectures.Wikipedia.DirichletDivisorProblem
import Mathlib.NumberTheory.Harmonic.Bounds
/-! A harmonic-square majorant for the divisor coefficients in the smoothed Voronoï sum. -/
noncomputable section
open Finset Real
namespace DirichletDivisorProblem.VoronoiSmoothing

def harmonicMass (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, (n.divisors.card:ℝ)/n

theorem harmonic_mass (N : ℕ) : harmonicMass N ≤ (1 + log N)^2 := by
  classical
  let S := Icc 1 N
  let R := S ×ˢ S
  let g := fun z : ℕ × ℕ => z.1*z.2
  let f := fun z : ℕ × ℕ => (z.1:ℝ)⁻¹*(z.2:ℝ)⁻¹
  have fiber {n : ℕ} (hn : n ∈ S) : R.filter (fun z => g z=n)=n.divisorsAntidiagonal := by
    ext z
    have pn : 0 < n := (mem_Icc.mp hn).1
    constructor
    · intro h
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp h).2,pn.ne'⟩
    · intro h
      have left := Nat.fst_mem_divisors_of_mem_antidiagonal h
      have right := Nat.snd_mem_divisors_of_mem_antidiagonal h
      have mem {d : ℕ} (hd : d ∈ n.divisors) : d ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd pn (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hn).2⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem left,mem right⟩,(Nat.mem_divisorsAntidiagonal.mp h).1⟩
  have value {n : ℕ} (hn : n ∈ S) : (n.divisors.card:ℝ)/n = ∑ z ∈ R with g z=n,f z := by
    rw [fiber hn]
    have C : n.divisorsAntidiagonal.card=n.divisors.card := by rw [←Nat.map_div_right_divisors,card_map]
    calc
      _ = ∑ _z ∈ n.divisorsAntidiagonal,(n:ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul,C,div_eq_mul_inv]
      _ = _ := by
        apply sum_congr rfl
        intro z hz
        have eq := Nat.mem_divisorsAntidiagonal.mp hz
        change (n:ℝ)⁻¹=(z.1:ℝ)⁻¹*(z.2:ℝ)⁻¹
        rw [←eq.1,Nat.cast_mul,mul_inv_rev,mul_comm]
  have H : (∑ n ∈ S,(n:ℝ)⁻¹) ≤ 1+log N := by
    simpa only [S,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log N
  calc
    harmonicMass N = ∑ n ∈ S,∑ z ∈ R with g z=n,f z := sum_congr rfl fun n hn => value hn
    _ = ∑ z ∈ R with g z ∈ S,f z := sum_fiberwise_eq_sum_filter _ _ _ _
    _ ≤ ∑ z ∈ R,f z := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => by dsimp [f];positivity)
    _ = (∑ n ∈ S,(n:ℝ)⁻¹)^2 := by rw [Finset.sum_product];simp only [f,←mul_sum,←sum_mul,sq]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun n _ => by positivity) H 2

#print axioms DirichletDivisorProblem.VoronoiSmoothing.harmonic_mass
end DirichletDivisorProblem.VoronoiSmoothing
