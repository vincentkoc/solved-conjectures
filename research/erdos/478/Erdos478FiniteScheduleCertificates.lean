import Erdos478GapCertificates23To37
import Erdos478GapCertificates41To53
import Erdos478GapCertificates59To67
import Erdos478GapCertificates71To79
import Erdos478CertifiedPoissonSchedule

/-! The modular witnesses exhaust the prime lengths in the closed interval. -/
namespace Erdos478.FrobeniusCertificates

theorem certified_interval {k : ℕ} (prime : k.Prime) (lo : 23≤k) (hi : k≤79) : certifiedLength k := by
  have all : ∀ j : Fin 14,certifiedLength (intervalTable j).val := by
    intro j
    fin_cases j
    · exact certified_23
    · exact certified_29
    · exact certified_31
    · exact certified_37
    · exact certified_41
    · exact certified_43
    · exact certified_47
    · exact certified_53
    · exact certified_59
    · exact certified_61
    · exact certified_67
    · exact certified_71
    · exact certified_73
    · exact certified_79
  obtain ⟨i,small,eq⟩ := (interval_covers k).mpr ⟨prime,lo,hi⟩
  rw [←eq,interval_at small]
  exact all ⟨i,small⟩

#print axioms certified_interval
end Erdos478.FrobeniusCertificates
