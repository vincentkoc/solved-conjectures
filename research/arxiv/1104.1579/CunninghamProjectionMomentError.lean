import CunninghamCenteredPrimeMoments

/-! Moment transfer for an arbitrary real linear combination of the
coordinates, including projections with negative coefficients. -/
namespace CunninghamChain.OrbitMoments
open Finset PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

private theorem expand_sum {ι α : Type*} [Fintype ι] (P : Finset α) (w : α→ℝ)
    (v : α→ι→ℝ) (a : ι→ℝ) (k : ℕ) :
    ∑ p∈P,w p*(∑ i,a i*v p i)^k =
      ∑ u : Fin k→ι,(∏ i,a (u i))*(∑ p∈P,w p*∏ i,v p (u i)) := by
  simp_rw [Fintype.sum_pow,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro p _
  ring

theorem projection_error {ι : Type*} [Fintype ι] (a : ι→ℝ) (μ : ℝ) (x k y C : ℕ)
    (S : Finset ℕ) [∀ q : S,NeZero (q:ℕ)] (hy : 1≤y) (cp : 1≤C)
    (pr : ∀ q∈S,q.Prime) (small : ∀ q∈S,q≤y) (B : ι→(q : ℕ)→Finset (ZMod q))
    (unit : ∀ i,∀ q∈S,∀ z∈B i q,IsUnit z) (size : ∀ i,∀ q∈S,(B i q).card≤C) :
    |(∑ p∈x.primesLE,(∑ i,a i*(score S (B i) p-μ))^k)-
        x.primeCounting*unitAverage S (fun ω => (∑ i,a i*(unitScore S (B i) ω-μ))^k)| ≤
      (∑ i,|a i|)^k*((((C:ℝ)^k*((k:ℝ)+1)^k)*∑ m∈Icc 1 (y^k),E x m)*(1+|μ|)^k) := by
  let F (u : Fin k→ι) := ∑ p∈x.primesLE,∏ i,(score S (B (u i)) p-μ)
  let G (u : Fin k→ι) := x.primeCounting*unitAverage S (fun ω => ∏ i,(unitScore S (B (u i)) ω-μ))
  have raw (u : Fin k→ι) := centered_prime_model_error (univ : Finset (Fin k)) (fun _ => μ)
    x y C S hy cp pr small (fun i => B (u i)) (fun i _ => unit _) (fun i _ => size _)
  have e : (∑ p∈x.primesLE,(∑ i,a i*(score S (B i) p-μ))^k) =
      ∑ u : Fin k→ι,(∏ i,a (u i))*F u := by
    simpa only [one_mul,F] using expand_sum x.primesLE (fun _ => 1) (fun p i => score S (B i) p-μ) a k
  have g : x.primeCounting*unitAverage S (fun ω => (∑ i,a i*(unitScore S (B i) ω-μ))^k) =
      ∑ u : Fin k→ι,(∏ i,a (u i))*G u := by
    unfold G unitAverage productAverage
    rw [expand_sum,mul_sum]
    apply sum_congr rfl
    intro u _
    ring
  rw [e,g,←sum_sub_distrib,Fintype.sum_pow,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro u _
  rw [←mul_sub,abs_mul,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (by simpa [F,G] using raw u) (prod_nonneg fun _ _ => abs_nonneg _)

#print axioms projection_error
end
end CunninghamChain.OrbitMoments
