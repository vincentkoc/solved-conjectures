import HosoyaTwoFifthsPrimality
import HosoyaSmallHalfFactorCandidates

/-! The Fibonacci or Lucas factor alone certifies every even-index prime with one explicit false positive. -/
namespace Arxiv.«2211.10788».HalfIndexOrder
noncomputable section

theorem full_half_factor_certificate (upper : Bool) (m : ℕ) :
    HasOrderCertificate (value upper m) (halfIndexFactors upper (m+1)).2 ↔
      (value upper m).Prime ∨ (upper=true ∧ m=1) := by
  let f := halfIndexFactors upper (m+1)
  let N := value upper m
  have val : N=f.1*f.2+1 := value_factored upper m
  obtain ⟨hp,_,rp,sz⟩ := factor_bounds upper m
  change HasOrderCertificate N f.2 ↔ N.Prime ∨ _
  constructor
  · intro cert
    by_cases yes : N.Prime
    · exact Or.inl yes
    apply Or.inr
    by_cases large : 17 ≤ m
    · have cut : 2039*1^4≤f.2 := by simpa using large_half_order large upper
      exact (yes ((certified_partial_factor upper m f.2 1 (one_mul _).symm rp cut).mpr cert)).elim
    obtain ⟨k,kp,bound,_,div,low⟩ := small_candidate val hp rp sz (one_mul _).symm rp cert yes
    have ex := exceptional_small_candidate upper (by omega : m<17) kp (by omega) div low
    obtain ⟨rfl,eq|eq⟩ := ex
    · exact ⟨rfl,eq⟩
    · subst m
      have ev : 2∣value true 7 := by decide +kernel
      have impossible := certificate_dvd_pred rp cert Nat.prime_two ev
      exact (by decide +kernel : ¬(halfIndexFactors true 8).2∣2-1) impossible |>.elim
  · rintro (pr | ⟨rfl,rfl⟩)
    · apply certificate_of_prime pr
      rw [val,Nat.add_sub_cancel]
      exact dvd_mul_left _ _
    · change HasOrderCertificate 14 1
      exact ⟨1,by simp,by simp⟩

/-- For the upper diagonal the sole spurious full half-order witness is
at index four, whose value is fourteen. The lower diagonal has no exception. -/
theorem even_prime_iff_half_order (upper : Bool) (m : ℕ) (ok : upper=true → m≠1) :
    (value upper m).Prime ↔ HasOrderCertificate (value upper m) (halfIndexFactors upper (m+1)).2 := by
  rw [full_half_factor_certificate,or_iff_left (fun h => ok h.1 h.2)]

#print axioms full_half_factor_certificate
#print axioms even_prime_iff_half_order
end
end Arxiv.«2211.10788».HalfIndexOrder
