import CunninghamJonesPrimeDegreePopulation
import CunninghamJonesMovingOrderThreshold

/-! Every sub-log-square window admits a full-relative-density set of simultaneous prime degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Filter Finset
open scoped Topology Classical
noncomputable section

def primeWindowStable (H : ℕ→ℕ) (G : ℕ→Prop) (t : ℕ) : Prop :=
  ∀ q : ℕ, G q → q≤H t →
    Irreducible ((jonesSumPolynomial (jonesConstant t) q).map (Int.castRingHom ℚ))

theorem subsquare_prime_degrees {H : ℕ→ℕ}
    (small : Tendsto (fun t : ℕ => (H t:ℝ)/(Nat.log 2 t:ℝ)^2) atTop (𝓝 0)) :
    ∃ G : ℕ→Prop, (∀ q,G q → q.Prime ∧ Odd q) ∧
      Tendsto (fun X : ℕ => (((range (X+1)).filter G).card:ℝ)/X.primeCounting) atTop (𝓝 1) ∧
      Tendsto (fun T : ℕ => (((oddParameters T).filter (primeWindowStable H G)).card:ℝ)/(oddParameters T).card)
        atTop (𝓝 1) := by
  let early := (range (orderHeight 0)).sup H
  let L := fun q => if q≤early then 0 else tailoredLoss H q
  have grow : Tendsto L atTop atTop := by
    apply (tailored_loss_grows (subquadratic_log_budget small)).congr'
    filter_upwards [eventually_gt_atTop early] with q h
    simp [L,Nat.not_le.mpr h]
  refine ⟨sufficientOrder L,fun q h => ⟨h.1,h.2.1⟩,sufficient_order_density grow,?_⟩
  have promote : ∀ t,stablePrimeDegrees L t → primeWindowStable H (sufficientOrder L) t := by
    intro t ht q ok le
    have large : ¬q≤early := by
      intro tiny
      have bad := ok.2.2
      simp [L,tiny] at bad
      exact ok.1.ne_zero bad
    have late : orderHeight 0≤t := by
      by_contra! smallt
      exact large (le.trans (le_sup (s:=range (orderHeight 0)) (f:=H) (mem_range.mpr smallt)))
    apply ht q ok
    simpa only [orderCost,L,if_neg large] using tailored_loss_pays H q t late le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (typical_prime_degree_parameters L) tendsto_const_nhds
  · intro T
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have sub : (oddParameters T).filter (stablePrimeDegrees L) ⊆
        (oddParameters T).filter (primeWindowStable H (sufficientOrder L)) := by
      intro t ht
      obtain ⟨base,stable⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨base,promote t stable⟩
    exact Nat.cast_le.mpr (card_le_card sub)
  · intro T
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (card_filter_le (oddParameters T) (primeWindowStable H (sufficientOrder L)))

#print axioms subsquare_prime_degrees
end
end CunninghamChain.JonesFactorCounting
