import HosoyaPrecedingPrimeWindow

/-! At the canonical prime index all thousand preceding translates can be coprime to the same term. -/
namespace Arxiv.«2211.10788».SignedPrimeGcd
open Finset CunninghamChain.PrimeSeedSieve

private theorem window_certificate :
    1049<(1000:ℕ).factorial ∧ Nat.Coprime 1049 ((1000:ℕ).factorial) ∧
    Nat.Coprime ((1000:ℕ).factorial) (lucasFibonacciSum 1049) := by
  have pr : Nat.Prime 1049 := by norm_num1
  have lt : 1049<(1000:ℕ).factorial :=
    lt_of_lt_of_le (by decide : 1049<(7:ℕ).factorial) (Nat.factorial_le (by decide))
  refine ⟨lt,pr.coprime_iff_not_dvd.mpr (fun h => by have := pr.dvd_factorial.mp h;omega),?_⟩
  unfold lucasFibonacciSum
  decide +kernel

theorem thousand_preceding_prime_inputs (bv : BombieriVinogradov) :
    0 < mass (affineTests 0 1 (preceding 1000)) ∧
    (witnesses (affineTests 0 1 (preceding 1000))).Infinite := by
  obtain ⟨dens,inf⟩ := preceding_window_density bv 0 498 (d:=1) (by decide)
  have pass : ∃ a<(1000:ℕ).factorial,a.Coprime (1000:ℕ).factorial ∧ (1000:ℕ).factorial.Coprime (lucasFibonacciSum (0+1*a)) :=
    ⟨1049,window_certificate.1,window_certificate.2.1,by simpa using window_certificate.2.2⟩
  exact ⟨dens.mpr pass,inf.mpr pass⟩

#print axioms thousand_preceding_prime_inputs
end Arxiv.«2211.10788».SignedPrimeGcd
