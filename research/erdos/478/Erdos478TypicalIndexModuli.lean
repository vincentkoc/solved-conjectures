import Erdos478FactorialDecodingScale

/-! # Almost every modulus retains almost every factorial index -/
namespace Erdos478.ModularDecoding
open Finset Filter Real
noncomputable section

theorem failed_recoveries (p b h m : ℕ) :
    let I := Ico b (b+h)
    let tag := tagged (fun n : ℕ => n.factorial%p) m
    (I.filter (fun n => recover I tag (tag n)≠n)).card=indexLoss p b h m := by
  let I := Ico b (b+h)
  let tag := tagged (fun n : ℕ => n.factorial%p) m
  have counted := card_filter_add_card_filter_not (s:=I) (p:=fun n => recover I tag (tag n)=n)
  rw [count_recovered,show I.card=h by simp [I,Nat.card_Ico]] at counted
  change (I.filter (fun n => recover I tag (tag n)≠n)).card=h-(I.image tag).card
  change (I.image tag).card+(I.filter (fun n => recover I tag (tag n)≠n)).card=h at counted
  omega

/-- Count errors in recovering n from (n! mod p,n mod m), with all m in one dyadic interval. -/
theorem almost_all_decoded {ε η : ℝ} (he : 0<ε) (heta : 0<η) :
    ∀ᶠ h : ℕ in atTop,∀ p b M : ℕ,p.Prime → 0<b → b+h≤p →
      (h:ℝ)^(1/2+ε:ℝ)≤M →
      (↑(∑ m∈Ico M (2*M),indexLoss p b h m):ℝ)<η*(M:ℝ)*h := by
  filter_upwards [negligible_budget he heta,eventually_ge_atTop (1:ℕ)] with h small hh
  intro p b M prime pos fit scale
  have bound := interval_modulus_budget prime pos fit hh (Ico M (2*M))
  have realBound : (↑(∑ m∈Ico M (2*M),indexLoss p b h m):ℝ)≤(5*h*h.sqrt*gapDivisors h:ℕ) := by
    exact_mod_cast bound
  have hp : 0<(h:ℝ) := by exact_mod_cast hh
  calc
    _ ≤ _ := realBound
    _ < η*(h:ℝ)^(3/2+ε:ℝ) := small
    _ = η*((h:ℝ)^(1/2+ε:ℝ)*(h:ℝ)) := by rw [show (3/2+ε:ℝ)=(1/2+ε)+1 by ring,rpow_add hp,rpow_one]
    _ ≤ η*(M:ℝ)*h := by rw [←mul_assoc];gcongr

/-- Count whole classes with even one repeated factorial. The normalization is M². -/
theorem almost_all_classes_injective {ε η : ℝ} (he : 0<ε) (heta : 0<η) :
    ∀ᶠ h : ℕ in atTop,∀ p b M : ℕ,p.Prime → 0<b → b+h≤p →
      (h:ℝ)^(3/4+ε:ℝ)≤M →
      (↑(∑ m∈Ico M (2*M),(ambiguousClasses (Ico b (b+h)) (fun n => n.factorial%p) m).card):ℝ)
        <η*(M:ℝ)^2 := by
  filter_upwards [negligible_budget (show 0<2*ε by positivity) heta,eventually_ge_atTop (1:ℕ)] with h small hh
  intro p b M prime pos fit scale
  have bound := interval_ambiguous_budget prime pos fit hh (Ico M (2*M))
  have castBound := (Nat.cast_le (α:=ℝ)).mpr bound
  have hp : 0<(h:ℝ) := by exact_mod_cast hh
  calc
    _ ≤ _ := castBound
    _ < η*(h:ℝ)^(3/2+2*ε:ℝ) := small
    _ = η*((h:ℝ)^(3/4+ε:ℝ))^2 := by
      rw [show (3/2+2*ε:ℝ)=(3/4+ε)*(2:ℕ) by push_cast;ring,rpow_mul_natCast hp.le]
    _ ≤ η*(M:ℝ)^2 := by gcongr

#print axioms failed_recoveries
#print axioms almost_all_decoded
#print axioms almost_all_classes_injective
end
end Erdos478.ModularDecoding
