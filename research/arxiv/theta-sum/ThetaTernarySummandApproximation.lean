import ThetaFivePrimeMoment

/-! Stability of a summand average under a single-prime mean-square approximation. -/
namespace Arxiv.«2501.03234».ThetaTernarySummandApproximation
open Finset ThetaTernaryDeletion ThetaTernaryIncidence ThetaTernaryPacking ThetaFivePrimeMoment
noncomputable section

def first (A : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ t∈triples A A A n,f t.1

private def fibre (A : Finset ℕ) (n v : ℕ) := (triples A A A n).filter (fun t => t.1=v)

private theorem group (A : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) :
    first A n f=∑ v∈A,(fibre A n v).card*f v := by
  have h := sum_fiberwise_of_maps_to' (g:=fun t : Triple => t.1)
    (s:=triples A A A n) (t:=A) (fun t ht => (mem.mp ht).1) f
  simpa [first,fibre] using h.symm

theorem square (A : Finset ℕ) (n : ℕ) (f g : ℕ → ℝ) :
    (first A n f-first A n g)^2 ≤
      (five A n:ℝ)*(∑ p∈A,(f p-g p)^2) := by
  have hid : first A n f-first A n g=∑ v∈A,(fibre A n v).card*(f v-g v) := by
    simp_rw [mul_sub,sum_sub_distrib,group]
  have hs : ∑ p∈A,((fibre A n p).card:ℝ)^2 ≤ (five A n:ℝ) := by
    unfold five
    push_cast
    apply sum_le_sum
    intro p _
    apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun t : Triple => t.2.1)
    · rintro ⟨a,b,c⟩ ht
      obtain ⟨ht,ha⟩ := mem_filter.mp ht
      obtain ⟨_,hb,hc,hs⟩ := mem.mp ht
      change a=p at ha
      change a+b+c=n at hs
      change b∈completions A n p
      exact mem_filter.mpr ⟨hb,by omega,by rwa [show n-p-b=c by omega]⟩
    · rintro ⟨a,b,c⟩ hx ⟨d,e,f⟩ hy he
      obtain ⟨hx,ha⟩ := mem_filter.mp hx
      obtain ⟨hy,hd⟩ := mem_filter.mp hy
      have h₁ := (mem.mp hx).2.2.2
      have h₂ := (mem.mp hy).2.2.2
      change a+b+c=n at h₁
      change d+e+f=n at h₂
      change a=p at ha
      change d=p at hd
      change b=e at he
      have h : a=d := by omega
      have h' : c=f := by omega
      simp [h,he,h']
  rw [hid]
  exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul_of_nonneg_right hs
    (sum_nonneg (fun p _ => sq_nonneg (f p-g p))))

/-- The relative error in the mean summand is at most η if the single-prime
squared error budget is η²b²/(9C) times R/L. -/
theorem mean (A : Finset ℕ) (n : ℕ) (f g : ℕ → ℝ) {R L b C η : ℝ}
    (hR : 0<R) (hL : 0<L) (hb : 0<b) (hC : 0<C) (hη : 0≤η)
    (h₃ : b*R^2≤((triples A A A n).card:ℝ)*L^3)
    (h₅ : (five A n:ℝ)*L^5≤C*R^3)
    (he : (∑ p∈A,(f p-g p)^2)*L ≤ (η*b)^2*R/C) :
    |first A n f-first A n g|≤η*(triples A A A n).card := by
  let E := ∑ p∈A,(f p-g p)^2
  let d := first A n f-first A n g
  let t := ((triples A A A n).card:ℝ)
  have hE : 0≤E := sum_nonneg (fun p _ => sq_nonneg _)
  have hq := mul_le_mul h₅ he (mul_nonneg hE hL.le) (by positivity)
  have hs : d^2≤(five A n:ℝ)*E := square A n f g
  have h₁ := mul_le_mul_of_nonneg_right hs (show 0≤L^6 by positivity)
  have h₂ : C*R^3*((η*b)^2*R/C) = (η*b)^2*R^4 := by field_simp
  change (five A n:ℝ)*L^5*(E*L)≤_ at hq
  rw [h₂] at hq
  have hsmall : (|d| *L^3)^2≤(η*b*R^2)^2 := by
    rw [mul_pow,sq_abs]
    linarith only [hq,h₁]
  have hlin := le_of_sq_le_sq hsmall (show 0≤η*b*R^2 by positivity)
  have hcnt := mul_le_mul_of_nonneg_left h₃ hη
  apply (mul_le_mul_iff_left₀ (pow_pos hL 3)).mp
  change |d| *L^3≤(η*t)*L^3
  change _≤η*(t*L^3) at hcnt
  linarith only [hlin,hcnt]

#print axioms square
#print axioms mean
end
end Arxiv.«2501.03234».ThetaTernarySummandApproximation
