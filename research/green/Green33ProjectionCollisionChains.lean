import Green33ProjectionChainMoments

/-! Counting length-three paths through three specified fiber relations. -/

namespace Green33Projection

noncomputable section

open scoped Classical
open Finset

variable {X Y Z W : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

abbrev Fiber (f : X → Y) (y : Y) := {x : X // f x = y}
abbrev Wing (f : X → Y) (g : X → Z) (z : Z) :=
  Σ i : Fiber g z, Fiber f (f i.val)
abbrev Chain (f : X → Y) (g : X → Z) (h : X → W) :=
  Σ z : Z, Wing f g z × Wing h g z

private def degree (f : X → Y) (x : X) : ℝ := Fintype.card (Fiber f (f x))

omit [Fintype Y] in
private theorem degree_pos (f : X → Y) (x : X) : 0 < degree f x := by
  have : Nonempty (Fiber f (f x)) := ⟨⟨x, rfl⟩⟩
  unfold degree
  exact_mod_cast (Fintype.card_pos_iff.mpr this)

private theorem sum_fibers (g : X → Z) (t : X → ℝ) :
    (∑ z, ∑ i : Fiber g z, t i.val) = ∑ x, t x := by
  rw [← Fintype.sum_sigma']
  exact (Equiv.sigmaFiberEquiv g).sum_comp t

private theorem inv_degree_sum (f : X → Y) :
    (∑ x, (degree f x)⁻¹) ≤ Fintype.card Y := by
  rw [← sum_fibers f]
  calc
    _ ≤ ∑ _ : Y, (1 : ℝ) := by
      apply sum_le_sum
      intro y _
      have eqd (i : Fiber f y) : degree f i.val = (Fintype.card (Fiber f y) : ℝ) := by
        unfold degree
        rw [i.property]
      simp_rw [eqd]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      by_cases hz : Fintype.card (Fiber f y) = 0
      · simp [hz]
      · rw [mul_inv_cancel₀ (by exact_mod_cast hz : (Fintype.card (Fiber f y) : ℝ) ≠ 0)]
    _ = _ := by simp

private def mass (f : X → Y) (g : X → Z) (z : Z) : ℝ :=
  ∑ i : Fiber g z, degree f i.val

private def dualMass (f : X → Y) (g : X → Z) (z : Z) : ℝ :=
  ∑ i : Fiber g z, (degree f i.val)⁻¹

omit [Fintype Y] [Fintype Z] in
private theorem fiber_cs (f : X → Y) (g : X → Z) (z : Z) :
    (Fintype.card (Fiber g z) : ℝ) ^ 2 ≤ mass f g z * dualMass f g z := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fiber g z))
    (fun i _ => (degree_pos f i.val).le)
    (fun i _ => inv_nonneg.mpr (degree_pos f i.val).le)
    (r := fun _ => (1 : ℝ)) (fun i _ => by
      rw [mul_inv_cancel₀ (degree_pos f i.val).ne']; norm_num)
  simpa [mass, dualMass] using h

theorem chain_count (f : X → Y) (g : X → Z) (h : X → W) :
    Fintype.card X ^ 4 ≤ Fintype.card (Chain f g h) * Fintype.card Y *
      Fintype.card Z * Fintype.card W := by
  let n (z : Z) : ℝ := Fintype.card (Fiber g z)
  have hn : ∑ z, n z = (Fintype.card X : ℝ) := by
    simpa [n] using (sum_fibers g (fun _ => (1 : ℝ)))
  have hm (z : Z) : 0 ≤ mass f g z := sum_nonneg fun i _ => (degree_pos f i.val).le
  have hm' (z : Z) : 0 ≤ mass h g z := sum_nonneg fun i _ => (degree_pos h i.val).le
  have hu (z : Z) : 0 ≤ dualMass f g z :=
    sum_nonneg fun i _ => inv_nonneg.mpr (degree_pos f i.val).le
  have hu' (z : Z) : 0 ≤ dualMass h g z :=
    sum_nonneg fun i _ => inv_nonneg.mpr (degree_pos h i.val).le
  have hw := four_sum n (fun z => mass f g z * mass h g z)
    (dualMass f g) (dualMass h g) (fun _ => 1)
    (fun z => mul_nonneg (hm z) (hm' z)) hu hu' (fun _ => zero_le_one)
    (fun z => by
      have e := mul_le_mul (fiber_cs f g z) (fiber_cs h g z)
        (sq_nonneg _) (mul_nonneg (hm z) (hu z))
      dsimp [n]
      linarith only [e])
  have hc : (Fintype.card (Chain f g h) : ℝ) =
      ∑ z, mass f g z * mass h g z := by
    simp [Chain, mass, degree, Fintype.card_sigma, Fintype.card_prod]
  have hf : ∑ z, dualMass f g z ≤ Fintype.card Y := by
    change (∑ z, ∑ i : Fiber g z, (degree f i.val)⁻¹) ≤ _
    rw [sum_fibers g (fun i => (degree f i)⁻¹)]
    exact inv_degree_sum f
  have hh : ∑ z, dualMass h g z ≤ Fintype.card W := by
    change (∑ z, ∑ i : Fiber g z, (degree h i.val)⁻¹) ≤ _
    rw [sum_fibers g (fun i => (degree h i)⁻¹)]
    exact inv_degree_sum h
  rw [hn, ← hc] at hw
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hw
  have bound : (Fintype.card X : ℝ)^4 ≤
      Fintype.card (Chain f g h) * (Fintype.card Y : ℝ) *
      (Fintype.card W * (Fintype.card Z : ℝ)) := by
    apply hw.trans
    gcongr
    exact mul_nonneg (sum_nonneg fun i _ => hu' i) (Nat.cast_nonneg _)
  have final : (Fintype.card X : ℝ)^4 ≤
      Fintype.card (Chain f g h) * (Fintype.card Y : ℝ) *
      Fintype.card Z * Fintype.card W := by linarith only [bound]
  exact_mod_cast final

theorem nat_chain_count (f : X → Y) (g : X → Z) (h : X → W) :
    Nat.card X ^ 4 ≤ Nat.card (Chain f g h) * Nat.card Y * Nat.card Z * Nat.card W := by
  simpa only [Nat.card_eq_fintype_card] using chain_count f g h

#print axioms chain_count
#print axioms nat_chain_count

end

end Green33Projection
