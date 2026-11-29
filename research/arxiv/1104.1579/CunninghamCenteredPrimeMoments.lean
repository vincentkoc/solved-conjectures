import CunninghamPrimeModelMoments
import CunninghamMomentCentering

/-! Simultaneous centering at arbitrary deterministic means. Every raw
submoment is charged at a modulus no larger than the full moment cutoff. -/
namespace CunninghamChain.OrbitMoments
open Finset PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

private theorem reindex {ι : Type*} (T : Finset ι) (f : ι→ℝ) :
    (∏ i : Fin T.card,f (T.equivFin.symm i))=∏ i∈T,f i := by
  rw [←prod_coe_sort T f]
  exact Equiv.prod_comp T.equivFin.symm (fun i => f i)

theorem centered_prime_model_error {ι : Type*} (I : Finset ι) (μ : ι→ℝ) (x y C : ℕ)
    (S : Finset ℕ) [∀ q : S,NeZero (q:ℕ)] (hy : 1≤y) (cp : 1≤C)
    (pr : ∀ q∈S,q.Prime) (small : ∀ q∈S,q≤y) (B : ι→(q : ℕ)→Finset (ZMod q))
    (unit : ∀ i∈I,∀ q∈S,∀ a∈B i q,IsUnit a) (size : ∀ i∈I,∀ q∈S,(B i q).card≤C) :
    |(∑ p∈x.primesLE,∏ i∈I,(score S (B i) p-μ i))-
        x.primeCounting*unitAverage S (fun ω => ∏ i∈I,(unitScore S (B i) ω-μ i))| ≤
      (((C:ℝ)^I.card*((I.card:ℝ)+1)^I.card)*∑ m∈Icc 1 (y^I.card),E x m)*∏ i∈I,(1+|μ i|) := by
  let F (T : Finset ι) := ∑ p∈x.primesLE,∏ i∈T,score S (B i) p
  let G (T : Finset ι) := x.primeCounting*unitAverage S (fun ω => ∏ i∈T,unitScore S (B i) ω)
  have f := centered_sum I x.primesLE (fun _ => 1) (fun p i => score S (B i) p) μ
  simp only [one_mul] at f
  rw [f]
  have model : x.primeCounting*unitAverage S (fun ω => ∏ i∈I,(unitScore S (B i) ω-μ i))=centered I μ G := by
    let M (T : Finset ι) := unitAverage S (fun ω => ∏ i∈T,unitScore S (B i) ω)
    have g : unitAverage S (fun ω => ∏ i∈I,(unitScore S (B i) ω-μ i)) = centered I μ M := by
      unfold M unitAverage productAverage
      apply centered_sum
    rw [g]
    simp only [centered,mul_sum,G,M,mul_assoc]
  rw [model]
  apply centered_error I μ F G
  intro T sub
  have ti := mem_powerset.mp sub
  have le := card_le_card ti
  let e := T.equivFin.symm
  have h := prime_model_error x T.card y C S hy cp pr small (fun i => B (e i))
    (fun i => unit (e i) (ti (e i).2)) (fun i => size (e i) (ti (e i).2))
  have emp (p : ℕ) : (∏ i,score S (B (e i)) p)=∏ i∈T,score S (B i) p :=
    reindex T (fun i => score S (B i) p)
  have modl (ω : UnitDraw S) : (∏ i,unitScore S (B (e i)) ω)=∏ i∈T,unitScore S (B i) ω :=
    reindex T (fun i => unitScore S (B i) ω)
  simp_rw [emp,modl] at h
  apply h.trans
  have nonneg := sum_nonneg (s:=Icc 1 (y^T.card)) (fun m hm => E_nonneg x m (mem_Icc.mp hm).1)
  have smallE := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (a:=1) (Nat.pow_le_pow_right (show 0<y by omega) le)) (fun m hm _ => E_nonneg x m (mem_Icc.mp hm).1)
  have cp' : (1:ℝ)≤C := by exact_mod_cast cp
  have d : (T.card:ℝ)^T.card ≤ ((I.card:ℝ)+1)^I.card := by
    calc
      _ ≤ ((I.card:ℝ)+1)^T.card := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : T.card≤I.card+1)) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) I.card] : (1:ℝ)≤I.card+1) le
  exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ cp' le) d (by positivity) (by positivity))
    smallE nonneg (by positivity)

#print axioms centered_prime_model_error
end
end CunninghamChain.OrbitMoments
