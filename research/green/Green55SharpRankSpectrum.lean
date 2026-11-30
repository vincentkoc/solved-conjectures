import Green55BilinearRankTransport
import Green55BilinearBoxExtremizers

/-! # The exact rank spectrum for unit-score witnesses in Green 55 -/

open Finset Green55SplitPhaseCharacters Green55SplitPhaseCorrelation Green55BilinearRankPenalty
  Green55RankTruncationBlocks Green55BilinearRankTransport Green55BilinearBoxExtremizers
open scoped ComplexConjugate

namespace Green55SharpRankSpectrum

variable {p : ℕ} [Fact p.Prime]

noncomputable def statistic {n : ℕ} (f : V p n × V p n → ℂ) : ℝ :=
  (1 / (p^n : ℝ)) * ∑ h, Green55.boxNorm4 (multiplicativeDerivative (h,h) f)

theorem witness_unit (m : ℕ) (q : V p (m+m) × V p (m+m)) : ‖witness p m q‖ = 1 :=
  AddChar.norm_apply _ _

theorem unit_score (m : ℕ) : statistic (witness p m) = 1 := by
  let T : Bil (p := p) (V p (m+m)) := transport (blocks p m m).symm (truncation (p := p) m 0)
  have hw : witness p m = bilinearPhase T := by rfl
  rw [hw]
  simp [statistic,each_shift,V,ZMod.card,(Fact.out : p.Prime).ne_zero]

theorem cap (r s : ℕ) (T : Bil (p := p) (V p ((r+s)+(r+s))))
    (hr : Module.finrank (ZMod p) T.range ≤ r) (a b c : V p ((r+s)+(r+s)) → ℂ)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1) (hc : ∀ x, ‖c x‖ ≤ 1) :
    (p:ℝ)^s * ‖testValue (witness p (r+s)) T a b c‖^2 ≤ 1 := by
  let e := blocks p (r+s) (r+s)
  rw [transported_value]
  have h := rank_penalty (transport e T) (a ∘ e.symm) (b ∘ e.symm) (c ∘ e.symm)
    (fun x => ha _) (fun x => hb _) (fun x => hc _)
  rw [rank_transport] at h
  simp only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_add] at h
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have h' := h.trans (pow_le_pow_right₀ hp hr)
  apply (mul_le_mul_iff_right₀ (show 0 < (p:ℝ)^r by positivity)).mp
  simpa [mul_assoc,e] using h'

theorem attained {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (r s : ℕ) :
    ∃ (T : Bil (p := p) (V p ((r+s)+(r+s)))) (a b c : V p ((r+s)+(r+s)) → ℂ),
      Module.finrank (ZMod p) T.range ≤ r ∧ (∀ x, ‖a x‖ = 1) ∧
      (∀ x, ‖b x‖ = 1) ∧ (∀ x, ‖c x‖ = 1) ∧
      (p:ℝ)^s * ‖testValue (witness p (r+s)) T a b c‖^2 = 1 := by
  have hp' : 2 < p := by have := (Fact.out : p.Prime).two_le; omega
  have h₂ : (2:ZMod p) ≠ 0 := by
    have hpos : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp'
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp hpos)
  obtain ⟨B,a,b,c,hB,ha,hb,hc,he⟩ := Green55RankPenaltyAttainment.sharp h₂ r s
  let e := blocks p (r+s) (r+s)
  refine ⟨transport e.symm B,a ∘ e,b ∘ e,c ∘ e,by rwa [rank_transport],
    fun x => ha _,fun x => hb _,fun x => hc _,?_⟩
  rw [transported_value]
  change (p:ℝ)^s * ‖correlation (transport e (transport e.symm B))
    ((a ∘ e) ∘ e.symm) ((b ∘ e) ∘ e.symm) ((c ∘ e) ∘ e.symm)‖^2 = 1
  rw [untransport]
  have pull (g : Space p (r+s) → ℂ) : (g ∘ e) ∘ e.symm = g := by
    funext x
    change g (e (e.symm x)) = g x
    rw [e.apply_symm_apply]
  rw [pull a,pull b,pull c]
  simp only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_add] at he
  apply (mul_left_cancel₀ (show (p:ℝ)^r ≠ 0 by positivity))
  simpa [mul_assoc] using he

end Green55SharpRankSpectrum

#print axioms Green55SharpRankSpectrum.witness_unit
#print axioms Green55SharpRankSpectrum.unit_score
#print axioms Green55SharpRankSpectrum.cap
#print axioms Green55SharpRankSpectrum.attained
