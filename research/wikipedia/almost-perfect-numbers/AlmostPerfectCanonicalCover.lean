import AlmostPerfectCofactorCount

/-! # Covering every solution of the odd negative-shift congruence -/

namespace AlmostPerfectNumbers.NegativeShift
open Finset Nat QuasiperfectNumbers.DivisorSpacing
open scoped ArithmeticFunction.sigma

def candidates (M K : ℕ) (E : Finset ℕ) :=
  ((Icc 1 2).product (range (K+1))).biUnion (fun rk ↦ values M rk.1 rk.2 E)

theorem candidate_count {M K D H T : ℕ} (E : Finset ℕ) (dp : 0<D) (window : E ⊆ Icc D H)
    (bound : ∀ r ∈ Icc 1 2, ∀ e ∈ E, (σ 1 (r*e^2)).divisors.card≤T) :
    ((candidates M K E).card:ℝ) ≤ (2*(K+1):ℕ)*
      ((T:ℝ)*((M:ℝ)*(2/(D:ℝ)^2)+E.card)) := by
  let I := (Icc 1 2).product (range (K+1))
  have size : I.card=2*(K+1) := by simp [I]
  have inc : (candidates M K E).card ≤ ∑ i ∈ I, (values M i.1 i.2 E).card := card_biUnion_le
  calc
    _ ≤ ∑ i ∈ I, ((values M i.1 i.2 E).card:ℝ) := by exact_mod_cast inc
    _ ≤ ∑ _i ∈ I, (T:ℝ)*((M:ℝ)*(2/(D:ℝ)^2)+E.card) := by
      apply sum_le_sum
      intro i hi
      have rmem := (mem_product.mp hi).1
      exact values_count E (mem_Icc.mp rmem).1 dp window (bound _ rmem)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,size]

theorem canonical_coverage {n T j D Y : ℕ} (hn : 0<n) (sol : OddSigmaMinusOne n)
    (yp : 0<Y) (lo : Y≤n) (high : n≤(T^(4*j))^2) (cap : 2*Y≤T^(2*j))
    (scale : 4*T^2*D^2≤Y) (tau : n.divisors.card≤T) :
    n ∈ candidates (T^(4*j)) (T+1) (carrierSet T j D) := by
  obtain ⟨d,r,e,f,k,kind,shape,div,ds,lb,sup,ku,odd,res⟩ :=
    scale_factorization hn sol (y:=(Y:ℝ)) (by exact_mod_cast yp) (by exact_mod_cast lo)
  have rp : 0<r := by rcases kind with l|l <;> omega
  have ru : r≤2 := by omega
  have ep : 0<e := by
    apply Nat.pos_of_ne_zero
    intro z
    simp [shape,z] at hn
  have fp : 0<f := by
    apply Nat.pos_of_ne_zero
    intro z
    simp [shape,z] at hn
  have de := Nat.le_of_dvd (Nat.mul_pos rp (pow_pos ep _)) div
  have dpos : 0<d := Nat.pos_of_dvd_of_pos div (Nat.mul_pos rp (pow_pos ep _))
  have natlb : Y≤2*n.divisors.card^2*d := by exact_mod_cast lb
  have mid : Y≤4*T^2*e^2 := by
    apply natlb.trans
    have τ := Nat.pow_le_pow_left tau 2
    have b := Nat.mul_le_mul (Nat.mul_le_mul_left 2 τ) (de.trans (Nat.mul_le_mul_right _ ru))
    nlinarith only [b]
  have tp : 0<T := by
    apply Nat.pos_of_ne_zero
    intro z
    simp [z] at mid
    omega
  have dlow : D≤e := by
    have sq := Nat.le_of_mul_le_mul_left (scale.trans mid) (show 0<4*T^2 by positivity)
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp sq
  have mult : e*f ≤ T^(4*j) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    exact (Nat.le_mul_of_pos_left _ rp).trans (shape ▸ high)
  have eup := (Nat.le_mul_of_pos_right _ fp).trans mult
  have supported : e ∈ carrierSet T j D := by
    refine mem_biUnion.mpr ⟨2*d,mem_Icc.mpr ⟨by omega,?_⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨dlow,eup⟩,sup⟩⟩
    exact (Nat.mul_le_mul_left 2 (show d≤Y by exact_mod_cast ds)).trans cap
  refine mem_biUnion.mpr ⟨(r,k),mem_product.mpr ⟨mem_Icc.mpr ⟨rp,ru⟩,mem_range.mpr (by omega)⟩,?_⟩
  refine mem_biUnion.mpr ⟨e,supported,mem_image.mpr ⟨f,?_,shape.symm⟩⟩
  simp only [cofactors,odd,if_true,mem_filter,mem_range]
  exact ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ep).mpr ((mul_comm e f) ▸ mult)),
    by simpa only [Nat.cast_mul,Nat.cast_pow] using res⟩

end AlmostPerfectNumbers.NegativeShift

#print axioms AlmostPerfectNumbers.NegativeShift.candidate_count
#print axioms AlmostPerfectNumbers.NegativeShift.canonical_coverage
