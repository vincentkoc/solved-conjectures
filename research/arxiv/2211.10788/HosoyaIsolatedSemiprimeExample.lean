import HosoyaIsolatedDivisorIndices

/-! An isolated semiprime index occurs at the output prime 7039. -/
namespace Arxiv.«2211.10788».SparseIndexOrders
open AlmostPrimeSupport ArithmeticFunction

theorem semiprime_index_46 : Nat.IsAlmostPrime 2 46 := by
  constructor
  · decide
  · rw [show (46:ℕ)=2*23 by decide,cardFactors_mul (by decide) (by decide),
      cardFactors_apply_prime (by decide : Nat.Prime 2),cardFactors_apply_prime (by decide : Nat.Prime 23)]

theorem isolated_semiprime_7039 :
    Nat.Prime 7039 ∧ (∀ n, Nat.IsAlmostPrime 2 n → (7039 ∣ lucasFibonacciSum n ↔ n=46)) := by
  have hit : 7039 ∣ lucasFibonacciSum 46 := by norm_num [lucasFibonacciSum]
  let z := fibonacciStepRank 7039 1
  have rank (n : ℕ) : z ∣ n ↔ 7039 ∣ Nat.fib n := by simpa [z] using fibonacciStepRank_dvd_iff 7039 1 n
  have full : z ∣ 7038 := (rank _).mpr (by norm_num)
  have half : ¬ z ∣ 3519 := (rank _).not.mpr (by norm_num)
  have part : ¬ z ∣ 306 := (rank _).not.mpr (by norm_num)
  have forced (a b : ℕ) (eq : 7038=a*b) (pr : a.Prime) (miss : ¬ z ∣ b) : a ∣ z := by
    obtain ⟨c,hc⟩ := full
    have dv : a ∣ z*c := by rw [←hc,eq];exact dvd_mul_right _ _
    rcases pr.dvd_mul.mp dv with d | ⟨v,h⟩
    · exact d
    exfalso
    apply miss
    refine ⟨v,Nat.eq_of_mul_eq_mul_left pr.pos ?_⟩
    calc
      a*b = 7038 := eq.symm
      _ = z*c := hc
      _ = a*(z*v) := by rw [h];ac_rfl
  have both := Nat.lcm_dvd (forced 2 3519 (by decide) (by decide) half)
    (forced 23 306 (by decide) (by decide) part)
  have iso := (isolated_iff hit semiprime_index_46).mpr (show 46 ∣ z from both)
  refine ⟨by norm_num,fun n w => ⟨fun h => isolated_unique hit semiprime_index_46 iso h w,?_⟩⟩
  rintro rfl
  exact hit

#print axioms isolated_semiprime_7039
end Arxiv.«2211.10788».SparseIndexOrders
