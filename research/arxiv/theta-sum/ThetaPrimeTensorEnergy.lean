import ThetaShortPrimeOrthogonality

/-! Exact independence of finitely many prime phases in the primitive odd character mean. -/
namespace Arxiv.«2501.03234».ThetaPrimeTensorEnergy
open Finset Filter DirichletCharacter ThetaPrimitiveMomentLower ThetaCharacterPolynomialEnergy
open ThetaShortPrimeOrthogonality
noncomputable section

theorem independent {α : Type*} [Fintype α] (v : α → ℕ) (w : α → ℝ)
    (hv : Function.Injective v) (hpos : ∀ i,0<v i) :
    ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
      2*(∑ χ∈good p,‖∑ i,(w i:ℂ)*χ (v i:ZMod p)‖^2)=(p.totient:ℝ)*∑ i,w i^2 := by
  classical
  let B := ∑ i,v i
  filter_upwards [eventually_gt_atTop (2*B)] with p hp
  intro inst
  have hle (i) : v i≤B := single_le_sum (f:=v) (fun j _ => Nat.zero_le _) (mem_univ i)
  have H (i j) : 2*(corr (good p) (v i) (v j)).re = if i=j then (p.totient:ℝ) else 0 := by
    have a := small (p:=p) (hpos i) (hpos j) (show v i+v j<p by have := hle i; have := hle j; omega)
    have a' := congrArg Complex.re a
    split_ifs with h
    · subst j;simpa using a'
    · simpa [hv.ne h] using a'
  rw [identity]
  simp only [mul_sum]
  apply sum_congr rfl;intro i _
  calc
    _ = ∑ j,w i*w j*(if i=j then (p.totient:ℝ) else 0) := by
      apply sum_congr rfl;intro j _
      rw [←H]
      ring
    _ = _ := by simp [mul_ite,sq];ring

variable {ι : Type*} [Fintype ι] {k : ℕ}
def label (t : ι → ℕ) (a : ι → Fin k) : ℕ := ∏ j,t j ^ (a j).val

theorem unique_labels (t : ι → ℕ) (ht : ∀ j,(t j).Prime) (hinj : Function.Injective t) :
    Function.Injective (label (k:=k) t) := by
  classical
  have recover (a : ι → Fin k) (i : ι) : (label t a).factorization (t i)=(a i).val := by
    rw [label,Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (ht j).ne_zero)]
    simp_rw [(ht _).factorization_pow,Finsupp.single_apply]
    simp [hinj.eq_iff]
  intro a b he
  funext i
  apply Fin.ext
  rw [←recover a i,←recover b i,he]

theorem tensor (t : ι → ℕ) (ht : ∀ j,(t j).Prime) (hinj : Function.Injective t)
    (c : ι → Fin k → ℝ) : ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
    2*(∑ χ∈good p,‖∏ j,∑ a : Fin k,(c j a:ℂ)*(χ (t j:ZMod p))^a.val‖^2) =
      (p.totient:ℝ)*∏ j,∑ a,c j a^2 := by
  classical
  let w (a : ι → Fin k) := ∏ j,c j (a j)
  have h := independent (label t) w (unique_labels t ht hinj)
    (fun a => prod_pos fun j _ => pow_pos (ht j).pos _)
  filter_upwards [h] with p h
  intro inst
  have ex (χ : DirichletCharacter ℂ p) :
      (∏ j,∑ a : Fin k,(c j a:ℂ)*χ (t j:ZMod p)^a.val)=
        ∑ a : ι → Fin k,(w a:ℂ)*χ (label t a:ZMod p) := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl;intro a _
    simp [w,label,Nat.cast_prod,Finset.prod_mul_distrib]
  simp_rw [ex]
  rw [h,Fintype.prod_sum]
  congr 1
  apply sum_congr rfl;intro a _
  simp [w,Finset.prod_pow]

#print axioms independent
#print axioms unique_labels
#print axioms tensor
end
end Arxiv.«2501.03234».ThetaPrimeTensorEnergy
