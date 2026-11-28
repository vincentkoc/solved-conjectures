import Erdos478WindowSecondMoment
import Erdos478WindowImageLoss

/-! # Counting repeated factorial pairs in the exact positive window -/
namespace Erdos478.PrimeSpacing
open Finset WindowAverage
open scoped Classical
noncomputable section

private def offsets (p a H : ℕ) := (range (H+1)).sigma fun s => (range s).filter
  fun r => (a+r).factorial%p=(a+s).factorial%p

private def absolutePair (a : ℕ) (z : (_ : ℕ) × ℕ) := (a+z.2,z.1-z.2)

private theorem offsets_size (p a H : ℕ) : (offsets p a H).card=pairEnergy p a H := by
  simp only [offsets,card_sigma,card_filter,pairEnergy]

private theorem absolute_inj {p a H : ℕ} :
    Set.InjOn (absolutePair a) (offsets p a H : Finset _) := by
  intro x hx y hy eq
  obtain ⟨_,xm⟩ := mem_sigma.mp hx
  obtain ⟨_,ym⟩ := mem_sigma.mp hy
  have xs := mem_range.mp (mem_filter.mp xm).1
  have ys := mem_range.mp (mem_filter.mp ym).1
  obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj eq
  have right : x.2=y.2 := by omega
  have left : x.1=y.1 := by omega
  exact Sigma.ext left (heq_of_eq right)

/-- K can be any bound for the span. This allows one integer certificate
to bound every window of every smaller span and every start. -/
theorem energy_power_dvd {p a H K : ℕ} (hp : p.Prime) (ha : 1≤a) (endpt : a+H<p) (bound : H≤K) :
    p^((pairEnergy p a H).choose 2) ∣ certificate K K := by
  let F := (offsets p a H).image (absolutePair a)
  have size : F.card=pairEnergy p a H := (card_image_of_injOn absolute_inj).trans (offsets_size p a H)
  have data (x : ℕ×ℕ) (hx : x∈F) :
      (Collision p x.1 x.2 ∧ x.2≤K) ∧ a≤x.1 ∧ x.1≤a+H := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hr⟩ := mem_sigma.mp hz
    obtain ⟨hlt,eq⟩ := mem_filter.mp hr
    have h₁ := mem_range.mp hs
    have h₂ := mem_range.mp hlt
    dsimp [absolutePair,Collision]
    have index : a+z.2+(z.1-z.2)=a+z.1 := by omega
    exact ⟨⟨⟨by omega,by omega,by omega,by simpa only [index] using eq⟩,by omega⟩,by omega,by omega⟩
  rw [←size]
  apply second_moment_dvd hp F (fun x hx => (data x hx).1)
  intro x hx y hy
  have lo := (data x hx).2.1
  have hi := (data y hy).2.2
  omega

theorem energy_valuation {p a H K : ℕ} (hp : p.Prime) (ha : 1≤a) (endpt : a+H<p) (bound : H≤K) :
    (pairEnergy p a H).choose 2 ≤ (certificate K K).factorization p :=
  (hp.pow_dvd_iff_le_factorization (certificate_pos K K).ne').mp (energy_power_dvd hp ha endpt bound)

#print axioms energy_power_dvd
#print axioms energy_valuation
end
end Erdos478.PrimeSpacing
