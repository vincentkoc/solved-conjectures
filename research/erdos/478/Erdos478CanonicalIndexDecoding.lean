import Erdos478ExceptionalIndexModuli

/-! # The two decoding thresholds on the positive indices of Erdős 478 -/
namespace Erdos478.ModularDecoding
open Finset Filter
noncomputable section

/-- All observations use precisely the canonical positive domain and factorial residue. -/
theorem canonical_decoding_thresholds {ε δ η : ℝ} (he : 0<ε) (hd : 0<δ) (heta : 0<η) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ M : ℕ,
      let I := Ico 1 p
      let h := p-1
      let f := fun n : ℕ => n.factorial%p
      let S := Ico M (2*M)
      (((h:ℝ)^(1/2+ε:ℝ)≤M) →
        ((S.filter (fun m => δ*h≤(h-(I.image (tagged f m)).card:ℕ))).card:ℝ)<η*M) ∧
      (((h:ℝ)^(3/4+ε:ℝ)≤M) →
        ((S.filter (fun m => δ*m≤((ambiguousClasses I f m).card:ℝ))).card:ℝ)<η*M) := by
  obtain ⟨A,low⟩ := eventually_atTop.mp (exceptional_decoding_moduli he hd heta)
  obtain ⟨B,high⟩ := eventually_atTop.mp (exceptional_noninjective_moduli he hd heta)
  filter_upwards [eventually_ge_atTop (A+B+2)] with p hp
  intro prime M
  have eq : 1+(p-1)=p := by omega
  constructor
  · intro scale
    simpa only [indexLoss,eq] using low (p-1) (by omega) p 1 M prime (by decide) eq.le scale
  · intro scale
    simpa only [eq] using high (p-1) (by omega) p 1 M prime (by decide) eq.le scale

#print axioms canonical_decoding_thresholds
end
end Erdos478.ModularDecoding
