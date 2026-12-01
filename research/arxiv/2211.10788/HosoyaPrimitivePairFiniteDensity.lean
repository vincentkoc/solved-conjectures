import HosoyaPrimitiveOddBankProducts
import HosoyaPrimitivePairPrimeScores

/-! Exact ordinary prime density for a squarefree bank of simultaneous primitive tests. -/
namespace Arxiv.«2211.10788».SimultaneousPrimitive
open Polynomial Finset Filter Topology OddHosoyaAction OddHosoyaAction.QuadraticCRT AlmostPrimeSupport
open DicksonModels Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

theorem bank_mean (A : PrimeAverage) (s : Finset Nat.Primes) (odd : ∀ q∈s, Odd q.val)
    (h5 : five∈s) (h11 : eleven∈s) :
    Tendsto (fun X => A.avg X (primeScore s)) atTop (𝓝 ((3871/15457:ℝ)*∏ q∈s,(1-loss q.val))) := by
  let N := modulus s 0
  have on : Odd N := prod_induction (degree 0) Odd (fun _ _ => Odd.mul) odd_one (fun i _ => (odd i i.property).pow)
  let : NeZero N := ⟨on.pos.ne'⟩
  let h5N := (baseDivides 0 ⟨five,h5⟩).trans (divides 0 ⟨five,h5⟩)
  let h11N := (baseDivides 0 ⟨eleven,h11⟩).trans (divides 0 ⟨eleven,h11⟩)
  let w (x : (s × Bool) → ℕ) := ∏ i : s,keep (degree 0 i) (fun b => x (i,b))
  let F (M : Motion N) := ∏ i : s,weight i (M.reduce (divides 0 i))
  have L := odd_pair_mean A on h5N h11N (degree 0) (divides 0) w
  change Tendsto _ _ (𝓝 (uniform (Motion N) (fun M => if signProduct h5N h11N M=1 then F M else 0)/2)) at L
  have form (p : ℕ) : (if oddPair p then w (fun j => primeRoots (model ℤ (degree 0 j.1) j.2) p) else 0)=primeScore s p := by
    unfold primeScore
    by_cases o : oddPair p
    · simp only [o,if_true,w,QuadraticCRT.degree,Nat.zero_add,pow_one]
      exact Finset.prod_coe_sort s (fun q => keep q.val (fun b => primeRoots (model ℤ q.val b) p))
    · simp [o]
  simp_rw [form] at L
  rw [sign_half h5N h11N F] at L
  have fac (M : Motion N) : (∏ i : s,twist 0 i (M.reduce (divides 0 i))*weight i (M.reduce (divides 0 i)))=
      (signProduct h5N h11N M:ℝ)*F M := by rw [prod_mul_distrib,twists 0 h5 h11]
  have unsigned := Motion.coprime_product (degree (t:=s) 0) (coprime 0) (weight (s:=s))
  have signed := Motion.coprime_product (degree (t:=s) 0) (coprime 0) (fun i M => twist 0 i M*weight i M)
  simp_rw [fac] at signed
  change uniform _ F=_ at unsigned
  rw [unsigned,signed] at L
  simp_rw [weight_mean,twist_mean _ (odd _ (Subtype.property _))] at L
  have val := corrected_product s h5 h11
  rw [←prod_coe_sort s (fun q => 1-loss q.val),←prod_coe_sort s (fun q =>
    if q=five ∨ q=eleven then -loss q.val else 1-loss q.val)] at val
  rw [←prod_coe_sort s (fun q => 1-loss q.val),←val]
  convert L using 2 <;> ring

#print axioms bank_mean
end
end Arxiv.«2211.10788».SimultaneousPrimitive
