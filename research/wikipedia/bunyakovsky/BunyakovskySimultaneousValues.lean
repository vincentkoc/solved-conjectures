import BunyakovskyDyadicCount

/-! # Simultaneous almost-prime values under Schinzel's local condition -/

open Finset Filter Real Polynomial
open scoped Classical
namespace Bunyakovsky.AlmostPrimeValues

private theorem abs_product (fs : Finset ℤ[X]) (n : ℕ) :
    ((∏ f ∈ fs, f).eval (n:ℤ)).natAbs = ∏ f ∈ fs,(f.eval (n:ℤ)).natAbs := by
  rw [eval_prod]
  exact map_prod Int.natAbsHom _ _

/-- The bound counts prime factors of the entire product with multiplicity.
In particular every member of the family is rough at the same inputs. -/
theorem simultaneous_dyadic_count (fs : Finset ℤ[X]) (hs : SchinzelCondition fs) :
    let d := ∑ f ∈ fs, f.natDegree
    let L := 582*d+65
    ∃ C : ℝ, 0<C ∧ ∀ B : ℕ, ∀ᶠ X : ℕ in atTop,
      (X:ℝ) ≤ C*(1+log (X+1))^d *
        ((Ioc X (2*X)).filter (fun (n : ℕ) ↦
          Nat.IsAtMostAlmostPrime (L*d+1) (∏ f ∈ fs,(f.eval (n:ℤ)).natAbs) ∧
          ∀ f ∈ fs, ∀ p : ℕ, p.Prime → p ∣ (f.eval (n:ℤ)).natAbs → B<p ∧ 2*X<p^L)).card := by
  classical
  dsimp only
  let g := ∏ f ∈ fs, f
  have nz (f : ℤ[X]) (hf : f ∈ fs) : f ≠ 0 := by
    obtain ⟨n,hn⟩ := hs 2 Nat.prime_two
    rintro rfl
    exact hn 0 hf (by simp)
  have dg : g.natDegree = ∑ f ∈ fs,f.natDegree := natDegree_prod fs (fun f ↦ f) nz
  have sg : SchinzelCondition {g} := by
    intro p hp
    obtain ⟨n,hn⟩ := hs p hp
    refine ⟨n,?_⟩
    intro f hf hd
    obtain rfl : f = g := mem_singleton.mp hf
    have h : p ∣ ∏ t ∈ fs,(t.eval (n:ℤ)).natAbs := by
      rw [← abs_product]
      exact Int.natCast_dvd.mp hd
    exact hp.prime.not_dvd_finsetProd (fun a ha hdiv ↦ hn a ha (Int.natCast_dvd.mpr hdiv)) h
  obtain ⟨C,hC,good⟩ := dyadic_almost_prime_count g sg
  refine ⟨C,hC,fun B ↦ ?_⟩
  filter_upwards [good B] with X bound
  rw [dg] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (pow_nonneg (by
    have := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) X] : 1 ≤ (X:ℝ)+1); linarith) _))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hI,omega',rough⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hI,?_,?_⟩
  · simpa only [dg,g,abs_product] using omega'
  · intro f hf p hp hd
    apply rough p hp
    rw [show g = ∏ f ∈ fs,f from rfl,abs_product]
    exact hd.trans (dvd_prod_of_mem (fun t : ℤ[X] ↦ (t.eval (n:ℤ)).natAbs) hf)

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.simultaneous_dyadic_count
