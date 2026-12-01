import Green70PrescribedCliqueExtension
import Green70PeelingDepth

/-! # A refined bound for every positive peeling depth -/

namespace Green70RefinedDepthBound

open Green70ExtremeLayerGeometry Green70LayerSizeProfile Green70PeelingDepth
open Green70PrescribedCliqueExtension
open scoped Classical

theorem step_estimate {m b t w z : ℕ} (ht : 1 ≤ t) (htw : t ≤ w) (hz : 1 ≤ z)
    (hm : m + 2*t ≤ w*(b+1)) (hb : b ≤ 1+(t-1)*z) :
    m+b ≤ 1+(w-1)*(w+1)*z := by
  have hsum : t + (w-t) = w := by omega
  have hdiff : (t-1)+(w-t) = w-1 := by omega
  have htwo : 2 ≤ (w+1)*z := by
    have := Nat.mul_le_mul_left (w+1) hz
    omega
  have hcost := Nat.mul_le_mul_right (w-t) htwo
  suffices m+b+2*t ≤ 1+(w-1)*(w+1)*z+2*t by omega
  calc
    _ ≤ (w+1)*b+w := by nlinarith only [hm]
    _ ≤ (w+1)*(1+(t-1)*z)+w := by gcongr
    _ ≤ _ := by rw [← hdiff]; nlinarith only [hcost,hsum]

theorem empty_core_bound {P Q : Finset Point} (hc : AmbientClosed P Q) (he : core Q = ∅) :
    Q.card ≤ visibleSize P Q := by
  have h := one_layer hc
  have hu := mono (P := P) (E := vertices Q) (F := Q) (Finset.filter_subset ..)
  rw [he] at h
  simp only [Finset.card_empty,zero_add,mul_one] at h
  omega

theorem positive_size {P Q : Finset Point} (hq : Q.Nonempty) : 1 ≤ visibleSize P Q := by
  obtain ⟨x,hx⟩ := hq
  have hs : ({x} : Finset Point) ⊆ Q := Finset.singleton_subset_iff.mpr hx
  simpa using le_visibleSize (P := P) hs (by simp)

theorem cardinal_bound {P : Finset Point} (j : ℕ) (Q : Finset Point) (hc : AmbientClosed P Q)
    (he : after (j+1) Q = ∅) : Q.card ≤ 1+(visibleSize P Q-1)*(visibleSize P Q+1)^j := by
  induction j generalizing Q with
  | zero =>
    have hu := empty_core_bound hc he
    simp only [pow_zero,mul_one]
    omega
  | succ j ih =>
    let w := visibleSize P Q
    let t := visibleSize P (core Q)
    have hw : 1 ≤ (w+1)^j := one_le_pow₀ (by omega)
    by_cases h0 : core Q = ∅
    · have hu : Q.card ≤ w := empty_core_bound hc h0
      have hp : 1 ≤ (w+1)^(j+1) := one_le_pow₀ (by omega)
      have hm := Nat.mul_le_mul_left (w-1) hp
      change Q.card ≤ 1+(w-1)*(w+1)^(j+1)
      omega
    · have ht : 1 ≤ t := positive_size (Finset.nonempty_iff_ne_empty.mpr h0)
      have htw : t ≤ w := mono Finset.sdiff_subset
      obtain ⟨T,hT,hv,hs⟩ := attained P (core Q)
      have cost := charged_bound hc hT hv
      change T.card = t at hs
      rw [hs] at cost
      have hb := ih (core Q) (closed_core hc) he
      have hb' : (core Q).card ≤ 1+(t-1)*(w+1)^j := by
        apply hb.trans
        change 1+(t-1)*(t+1)^j ≤ _
        gcongr
      have hu := step_estimate ht htw hw cost hb'
      have hcard := Finset.card_sdiff_add_card_eq_card (s := vertices Q) (t := Q) (Finset.filter_subset ..)
      change (core Q).card + (vertices Q).card = Q.card at hcard
      change Q.card ≤ 1+(w-1)*(w+1)^(j+1)
      rw [pow_succ',← Nat.mul_assoc,← hcard,Nat.add_comm (core Q).card]
      exact hu

theorem two_layers {P : Finset Point} (h : after 2 P = ∅) :
    P.card ≤ (visibleSize P P)^2 := by
  have he := cardinal_bound 1 P (fun _ hp _ => hp) h
  by_cases h0 : P = ∅
  · simp [h0]
  have hp := positive_size (P := P) (Finset.nonempty_iff_ne_empty.mpr h0)
  obtain ⟨a,ha⟩ : ∃ a, visibleSize P P = a+1 := ⟨visibleSize P P-1,by omega⟩
  rw [ha] at he ⊢
  simp only [Nat.add_sub_cancel,pow_one] at he
  nlinarith only [he]

end Green70RefinedDepthBound

#print axioms Green70RefinedDepthBound.step_estimate
#print axioms Green70RefinedDepthBound.empty_core_bound
#print axioms Green70RefinedDepthBound.positive_size
#print axioms Green70RefinedDepthBound.cardinal_bound
#print axioms Green70RefinedDepthBound.two_layers
