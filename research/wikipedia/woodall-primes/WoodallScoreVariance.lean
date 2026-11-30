import WoodallPrimeMoments

/-! # Uniform second moment for divisibility of original Woodall terms -/

namespace WoodallPrimes.ResidueDistribution
open Finset

noncomputable def score (S : Finset ℕ) (x : ℕ) := ∑ p ∈ S, mark p x
noncomputable def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, 1/(p:ℝ)
noncomputable def cost (S : Finset ℕ) : ℝ := ∑ p ∈ S, (p:ℝ)

private theorem score_lower {D A : ℕ} (hA : 0 < A) (N : ℕ) (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime) (hc : ∀ p ∈ S, (2*D).Coprime p) :
    N * mass S - cost S ≤ ∑ i ∈ range N, score S (D*i+A) := by
  simp only [mass,cost,score,mul_sum,←sum_sub_distrib]
  rw [sum_comm (s:=range N)]
  apply sum_le_sum
  intro p hp
  have : NeZero p := ⟨(pr p hp).ne_zero⟩
  have h := (abs_le.mp (mark_error (hc p hp) hA N)).1
  simp only [div_eq_mul_inv,one_mul] at h ⊢
  linarith only [h]

private theorem score_square_upper {D A : ℕ} (hA : 0 < A) (N : ℕ) (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime) (hc : ∀ p ∈ S, (2*D).Coprime p) :
    (∑ i ∈ range N, (score S (D*i+A))^2) ≤ N*(mass S)^2+(cost S)^2+N*mass S+cost S := by
  classical
  let w := fun p : ℕ => 1/(p:ℝ)
  let l := fun p : ℕ => (p:ℝ)
  have loc (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) :
      (∑ i ∈ range N, mark p (D*i+A) * mark q (D*i+A)) ≤
        N*(w p*w q) + l p*l q + (if p=q then N*w p+l p else 0) := by
    by_cases e : p=q
    · subst q
      simp only [ite_true,←sq,mark_sq]
      have : NeZero p := ⟨(pr p hp).ne_zero⟩
      have h := (abs_le.mp (mark_error (hc p hp) hA N)).2
      dsimp only [w,l]
      simp only [div_eq_mul_inv,one_mul] at h ⊢
      nlinarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg (p:ℝ)⁻¹),sq_nonneg (p:ℝ)]
    · simp only [if_neg e,add_zero]
      have h := (abs_le.mp (pair_mark_error (pr p hp) (pr q hq) e (hc p hp) (hc q hq) hA N)).2
      dsimp [w,l]
      linarith
  have bound := sum_le_sum (s:=S) (fun p hp => sum_le_sum (s:=S) (fun q hq => loc p hp q hq))
  have swap (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ p ∈ S, ∑ q ∈ S, ∑ i ∈ range N, f p q i) =
        ∑ i ∈ range N, ∑ p ∈ S, ∑ q ∈ S, f p q i := by
    simp_rw [sum_comm (s:=S) (t:=range N)]
  rw [swap] at bound
  simp only [←mul_sum,←sum_mul] at bound
  have diag : ∑ p ∈ S, ∑ q ∈ S, (if p=q then (N:ℝ)*w p+l p else 0) =
      N*(∑ p ∈ S, w p) + ∑ p ∈ S, l p := by simp [mul_sum,sum_add_distrib]
  unfold score mass cost
  simp only [sum_add_distrib,←mul_sum,←sum_mul,diag] at bound
  simpa only [w,l,pow_two,add_assoc] using bound

theorem score_variance {D A : ℕ} (hA : 0 < A) (N : ℕ) (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime) (hc : ∀ p ∈ S, (2*D).Coprime p) :
    (∑ i ∈ range N, (score S (D*i+A)-mass S)^2) ≤
      N*mass S + 3*(cost S)^2 + 2*cost S := by
  have ex (x : ℕ) : (score S x-mass S)^2 =
    (score S x)^2-(2*mass S)*score S x+(mass S)^2 := by ring
  simp_rw [ex]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
  have m : 0 ≤ mass S := by unfold mass; positivity
  have hmc : mass S ≤ cost S := by
    apply sum_le_sum
    intro p hp
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (pr p hp).one_le
    exact ((div_le_one (by linarith : 0 < (p:ℝ))).mpr h1).trans h1
  nlinarith only [score_square_upper hA N S pr hc,
    mul_le_mul_of_nonneg_left (score_lower hA N S pr hc) (show 0 ≤ 2*mass S by positivity),
    mul_le_mul_of_nonneg_right hmc (m.trans hmc),m.trans hmc]

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.score_variance
