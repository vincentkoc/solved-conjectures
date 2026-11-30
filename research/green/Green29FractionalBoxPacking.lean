import Green29ExactBoxCover

/-! The opposite corners of the doubled box give a dual certificate
for the fractional, and hence also the ordinary, translate-cover cost. -/

namespace Green29FractionalBoxPacking

open Finset Green29ExactBoxCover Green29IntegerIntervalRoots Green29CartesianRootCapacity
  Green29FractionalTranslateCovers
open scoped Pointwise

theorem certificate {G : Type*} [Group G] [DecidableEq G] {K : ℝ}
    (hK : 0<K) {A T : Finset G} (cover : Cover K A) (inside : T ⊆ A^2)
    (packed : ∀ g : G, (T.filter (fun x => g⁻¹*x ∈ A)).card ≤ 1) :
    (T.card:ℝ) ≤ K := by
  classical
  obtain ⟨F,w,wn,total,mass⟩ := cover.translates
  have bound : (T.card:ℝ)*K⁻¹ ≤ 1 := by
    calc
      _ = ∑ _ ∈ T, K⁻¹ := by simp
      _ ≤ ∑ x ∈ T, ∑ j : F, if j.val⁻¹*x ∈ A then w j else 0 :=
        sum_le_sum fun x hx => mass x (inside hx)
      _ = ∑ j : F, ∑ x ∈ T, if j.val⁻¹*x ∈ A then w j else 0 := sum_comm
      _ ≤ ∑ j : F, w j := by
        apply sum_le_sum
        intro j _
        rw [←sum_filter]
        simp only [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast packed j.val) (wn j)).trans_eq
          (one_mul _)
      _ = _ := total
  rw [←div_eq_mul_inv] at bound
  simpa using (div_le_iff₀ hK).mp bound

theorem exact_lower {K : ℝ} {m : ℕ} (hm : 0 < m) (d : ℕ) (hK : 0<K)
    (cover : Cover K (cart d (block m))) : (2:ℝ)^d ≤ K := by
  let T := cart d (ends (m*2))
  have sz : T.card = 2^d := by dsimp [T]; rw [card_cart,two_ends (by omega)]
  have includeT : T ⊆ (cart d (block m))^2 := by
    intro x hx
    rw [cart_pow,block_pow]
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := Fintype.mem_piFinset.mp hx i
    change x i ∈ ends (m*2) at hi
    simp only [ends,mem_insert,mem_singleton] at hi
    rcases hi with hi|hi <;> rw [hi] <;> apply mem_block.mpr <;>
      simp <;> omega
  have packed (g : Fin d → Multiplicative ℤ) :
      (T.filter (fun x => g⁻¹*x ∈ cart d (block m))).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xc,xb⟩ := mem_filter.mp hx
    obtain ⟨yc,yb⟩ := mem_filter.mp hy
    ext i
    have xm := Fintype.mem_piFinset.mp xc i
    have ym := Fintype.mem_piFinset.mp yc i
    change x i ∈ ends (m*2) at xm
    change y i ∈ ends (m*2) at ym
    have xx := mem_block.mp (Fintype.mem_piFinset.mp xb i)
    have yy := mem_block.mp (Fintype.mem_piFinset.mp yb i)
    change -(m:ℤ) ≤ -(g i).toAdd+(x i).toAdd ∧ -(g i).toAdd+(x i).toAdd ≤ m at xx
    change -(m:ℤ) ≤ -(g i).toAdd+(y i).toAdd ∧ -(g i).toAdd+(y i).toAdd ≤ m at yy
    simp only [ends,mem_insert,mem_singleton] at xm ym
    change (x i).toAdd=(y i).toAdd
    change (x i).toAdd = -((m*2:ℕ):ℤ) ∨ (x i).toAdd=((m*2:ℕ):ℤ) at xm
    change (y i).toAdd = -((m*2:ℕ):ℤ) ∨ (y i).toAdd=((m*2:ℕ):ℤ) at ym
    omega
  have h := certificate hK cover includeT packed
  simpa [sz] using h

theorem exact_parameter {m : ℕ} (hm : 0 < m) (d : ℕ) {K : ℝ} (hK : 1≤K) :
    Cover K (cart d (block m)) ↔ (2:ℝ)^d ≤ K := by
  constructor
  · exact exact_lower hm d (by linarith)
  · intro h
    exact of_approx ((approximate hm d).mono h)

end Green29FractionalBoxPacking

#print axioms Green29FractionalBoxPacking.certificate
#print axioms Green29FractionalBoxPacking.exact_lower
#print axioms Green29FractionalBoxPacking.exact_parameter
