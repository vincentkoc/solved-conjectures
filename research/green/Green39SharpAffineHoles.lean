import Green39TypicalDifferenceSet
import Green39AdaptiveAffineHoles

/-! # The exact critical uncovered fraction for adaptive affine images -/

open Finset Filter Topology Real Green39ReflectedMean Green39TypicalDifferenceSet
open Green39AdaptiveAffineHoles Green39ReflectedCentres Green39CatalogueTails
open Green39CyclicAffineCatalogue Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39SharpAffineHoles

noncomputable local instance (priority := 2000) (p : ℕ) : DecidableEq (ZMod p) :=
  fun a b => Classical.propDecidable (a=b)

noncomputable def succeeds (p c : ℕ) [NeZero p] (ε : ℝ) (A : Finset (ZMod p)) : Prop :=
  (¬bad p c ε A) ∧ ∃ v : Fin c → ZMod p,
    holes (transforms (shapes v)) A ≤ (exp (-(c:ℝ))+ε)*p

private theorem power_margin (c : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ (exp (-1)+δ)^c ≤ exp (-(c:ℝ))+ε := by
  have top : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have zero := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop top
  have limit := ((zero.const_add (exp (-1))).pow c)
  have eq : (exp (-1))^c=exp (-(c:ℝ)) := by rw [←exp_nat_mul];congr 1;ring
  simp only [add_zero,eq] at limit
  obtain ⟨k,h⟩ := (limit.eventually_lt_const (lt_add_of_pos_right _ he)).exists
  exact ⟨1/((k:ℝ)+1),by positivity,h.le⟩

theorem chance_or {G : Type*} [Fintype G] (k : ℕ) (P Q : Finset G → Prop) :
    chance (fun A => P A ∨ Q A) k ≤ chance P k + chance Q k := by
  classical
  have sets : good (fun A => P A ∨ Q A) k = good P k ∪ good Q k := by
    ext A;simp [and_or_left]
  unfold chance
  rw [sets,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_union_le (good P k) (good Q k)

theorem failure_vanishes {c : ℕ} (cp : 0<c) {ε η : ℝ} (he : 0<ε) (hp : 0<η) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], p.sqrt=k →
      chance (fun A => ¬succeeds p c ε A) k < η := by
  obtain ⟨δ,dp,margin⟩ := power_margin c he
  filter_upwards [uniform_moduli cp he (half_pos hp),upper_tail dp (half_pos hp)] with k lower upper
  intro p _ eq
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have sub := chance_mono k (P:=fun A => ¬succeeds p c ε A) (Q:=fun A =>
    bad p c ε A ∨ (exp (-1)+δ)*p ≤ holes (reflect p) A) (by
      intro A failure
      by_cases first : bad p c ε A
      · exact Or.inl first
      by_cases second : (exp (-1)+δ)*p ≤ holes (reflect p) A
      · exact Or.inr second
      exfalso
      apply failure
      refine ⟨first,?_⟩
      obtain ⟨v,hv⟩ := centred_power A c
      refine ⟨v,hv.trans ?_⟩
      have raw := lt_of_not_ge second
      have ratio : ((((A-A)ᶜ.card:ℕ):ℝ)/p) ≤ exp (-1)+δ := by
        apply (div_le_iff₀ pp).mpr
        simpa only [holes,reflect,difference_only] using raw.le
      rw [mul_comm (p:ℝ)]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) ratio c).trans margin) pp.le)
  apply sub.trans_lt
  apply (chance_or k ..).trans_lt
  linarith only [lower p eq,upper p eq]

theorem complement_chance {G : Type*} [Fintype G] {k : ℕ} (fit : k≤Fintype.card G)
    (P : Finset G → Prop) : chance P k + chance (fun A => ¬P A) k = 1 := by
  classical
  let _ : ∀ x, Decidable (¬P x) := fun _ => Classical.propDecidable _
  have card := card_filter_add_card_filter_not (s:=(univ : Finset G).powersetCard k) P
  have den : (0:ℝ)<(Fintype.card G).choose k := by exact_mod_cast Nat.choose_pos fit
  unfold chance good
  rw [←add_div, ←Nat.cast_add,card,card_powersetCard,card_univ,div_self den.ne']

#print axioms failure_vanishes
#print axioms complement_chance

end Green39SharpAffineHoles
