import Erdos36CommonResidueCount

/-! Compare one coarse signed lag to every fine signed lag by averaging
the two window offsets and then the common residue inside a coarse cell. -/

open Finset Erdos36 Erdos36MovingWindowWeights Erdos36CommonResidueCount

namespace Erdos36SmoothedLagComparison

theorem expanded (A B : Finset ℤ) (x y : ℤ) (s : ℕ) :
    weight A x s*weight B y s =
      (∑ a∈range s,∑ b∈range s,bit A (x+a)*bit B (y+b))/(s:ℝ)^2 := by
  simp only [weight,count,div_mul_div_comm,←sq,sum_mul,mul_sum]
  rw [sum_comm]

theorem common_average (A B J : Finset ℤ) (k : ℤ) (L s : ℕ) (hs : 0<s)
    (D : ℝ) (bound : ∀ d : ℤ,(Overlap A B d:ℝ)≤D) :
    ∑ i∈J,∑ r∈range L,weight A (i*(L:ℤ)+r) s*weight B ((i-k)*(L:ℤ)+r) s ≤ D := by
  classical
  let f (u : ℤ × ℕ) (v : ℕ × ℕ) :=
    bit A (u.1*(L:ℤ)+u.2+v.1)*bit B ((u.1-k)*(L:ℤ)+u.2+v.2)
  let P := J ×ˢ range L
  let Q := range s ×ˢ range s
  have comm : (∑ u∈P,∑ v∈Q,f u v)=(∑ v∈Q,∑ u∈P,f u v) := sum_comm
  have cap : ∑ v∈Q,∑ u∈P,f u v ≤ ∑ _v∈Q,D := by
    apply sum_le_sum
    rintro ⟨a,b⟩ _
    simpa only [P,f,sum_product] using (count_residues A B J k a b L).trans (bound _)
  have sp : 0<(s:ℝ)^2 := by positivity
  simp_rw [expanded,←sum_div]
  apply (div_le_iff₀ sp).mpr
  calc
    _ = ∑ u∈P,∑ v∈Q,f u v := by simp only [P,Q,f,sum_product]
    _ = _ := comm
    _ ≤ _ := cap
    _ = _ := by simp [Q,sq]; ring

theorem uniform_lag (A B J : Finset ℤ) (d : ℤ) {L K : ℕ} (hL : 0<L) (hK : 0<K)
    (D : ℝ) (bound : ∀ k : ℤ,(Overlap A B k:ℝ)≤D) :
    ∑ i∈J,weight A (i*(L:ℤ)) (K*L)*weight B ((i-d)*(L:ℤ)) (K*L)
      ≤ D/L+2*J.card/K := by
  let s := K*L
  let f := fun (i : ℤ) (r : ℕ) =>
    weight A (i*(L:ℤ)+r) s*weight B ((i-d)*(L:ℤ)+r) s
  let g := fun i : ℤ => weight A (i*(L:ℤ)) s*weight B ((i-d)*(L:ℤ)) s
  have shift : ∑ i∈J,∑ _r∈range L,g i ≤ ∑ i∈J,∑ r∈range L,(f i r+2*(K:ℝ)⁻¹) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro r hr
    exact pair_shift A B _ _ hL hK (mem_range.mp hr).le
  have cap := common_average A B J d L s (Nat.mul_pos hK hL) D bound
  change ∑ i∈J,∑ r∈range L,f i r ≤ D at cap
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum] at shift
  change ∑ i∈J,g i ≤ _
  apply le_of_mul_le_mul_left (a:=(L:ℝ)) _ (by exact_mod_cast hL)
  rw [mul_add,mul_div_cancel₀ _ (by exact_mod_cast hL.ne' : (L:ℝ)≠0)]
  simp only [div_eq_mul_inv]
  nlinarith only [shift,cap]

end Erdos36SmoothedLagComparison
