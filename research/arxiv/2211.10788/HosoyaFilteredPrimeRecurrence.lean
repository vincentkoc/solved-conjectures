import HosoyaPrimeIndexOrderCriterion

/-! The only new isolated hits in a periodic filter of prime indices come from its modulus. -/
namespace Arxiv.«2211.10788».IsolatedPrimeDensity
open AlmostPrimeSupport
noncomputable section

def periodic (h : ℕ) (P : ℕ → Prop) := ∀ ⦃a b : ℕ⦄, a ≡ b [MOD h] → P a → P b

def occurs (P : ℕ → Prop) (p : ℕ) := ∃ q, q.Prime ∧ P q ∧ p∣lucasFibonacciSum q
def recurs (P : ℕ → Prop) (p : ℕ) := ∀ B : ℕ, ∃ q>B, q.Prime ∧ P q ∧ p∣lucasFibonacciSum q

theorem recur_at_reduced_hit {h m q : ℕ} [NeZero m] (hp : 0<h) {P : ℕ → Prop} (period : periodic h P)
    (hq : q.Prime) (keep : P q) (hit : m∣lucasFibonacciSum q)
    (ordinary : Recurring m 1) (free : ¬q∣h) : recurs P m := by
  let z := fibonacciStepRank m 1
  have nz : ¬q∣z := fun dv => ((isolated_iff hit hq.isAlmostPrime_one).mpr dv) ordinary
  have cop := (hq.coprime_iff_not_dvd.mpr free).mul_right (hq.coprime_iff_not_dvd.mpr nz)
  intro B
  obtain ⟨r,big,rp,cls⟩ := Nat.forall_exists_prime_gt_and_modEq B (Nat.mul_pos hp (index_rank_pos m)).ne' cop
  refine ⟨r,big,rp,period (cls.of_dvd (dvd_mul_right h z)).symm keep,?_⟩
  exact (hit_class hit r).mpr (cls.of_dvd (dvd_mul_left z h))

theorem isolated_filter_cover {h m : ℕ} [NeZero m] (hp : 0<h) {P : ℕ → Prop} (period : periodic h P)
    (one : occurs P m) (stop : ¬recurs P m) :
    (occurs (fun _ => True) m ∧ ¬Recurring m 1) ∨
      ∃ q∈h.primeFactors, m∣lucasFibonacciSum q := by
  obtain ⟨q,hq,hP,hit⟩ := one
  by_cases usually : Recurring m 1
  · have dv : q∣h := by_contra (fun no => stop (recur_at_reduced_hit hp period hq hP hit usually no))
    exact Or.inr ⟨q,Nat.mem_primeFactors.mpr ⟨hq,dv,hp.ne'⟩,hit⟩
  · exact Or.inl ⟨⟨q,hq,trivial,hit⟩,usually⟩

#print axioms recur_at_reduced_hit
#print axioms isolated_filter_cover
end
end Arxiv.«2211.10788».IsolatedPrimeDensity
