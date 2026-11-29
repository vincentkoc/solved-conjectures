import ThetaIndividualConductorEnergy
import ThetaOddConductorSupport

/-! Uniform bounds without a threshold, and the exact support on odd conductors. -/
namespace Arxiv.«2501.03234».ThetaAllConductorEnergy
open Finset Filter Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaSpectralVariance
open ThetaConductorLayerLower
noncomputable section

def energy (q : ℕ) : ℝ := if h : q=0 then 0 else ∑ u∈@layer q ⟨h⟩,u.mass

theorem at_level (q : ℕ) [NeZero q] : energy q=∑ u∈layer q,u.mass := dif_neg (NeZero.ne q)

theorem positive {q : ℕ} (ho : _root_.Odd q) (hq : 1<q) : 0 < energy q := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  obtain ⟨χ,hχ⟩ := ThetaOddConductorSupport.nonempty ho hq
  have hne := ThetaOddCharacterMean.ne_one ((mem_good _).mp hχ).1
  have hn := norm_pos_iff.mpr (LFunction_apply_one_ne_zero hne)
  have H : 0 < ∑ ψ∈good q,‖LFunction ψ 1‖^4 :=
    sum_pos' (fun ψ _ => by positivity) ⟨χ,hχ,pow_pos hn _⟩
  have ht := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr ho.pos)
  rw [at_level]
  have hr := Nat.cast_pos (α:=ℝ).mpr ho.pos
  exact (div_pos H (mul_pos (mul_pos (by norm_num) hr) (pow_pos ht 2))).trans_le (ThetaEveryConductorLower.finite ho hq)

private theorem finite_bounds {P : ℕ → Prop} {f : ℕ → ℝ} (h : ∀ q,P q → 0 < f q) (N : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ q<N,P q → c ≤ f q ∧ f q ≤ C := by
  induction N with
  | zero => exact ⟨1,1,one_pos,one_pos,fun q hq => (Nat.not_lt_zero _ hq).elim⟩
  | succ N ih =>
    obtain ⟨a,b,ha,hb,H⟩ := ih
    by_cases hN : P N
    · refine ⟨min a (f N),max b (f N),lt_min ha (h N hN),hb.trans_le (le_max_left ..),?_⟩
      intro q hq hp
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hq|rfl
      · exact ⟨(min_le_left ..).trans (H q hq hp).1,((H q hq hp).2).trans (le_max_left ..)⟩
      · exact ⟨min_le_right ..,le_max_right ..⟩
    · refine ⟨a,b,ha,hb,?_⟩
      intro q hq hp
      have hne : q≠N := fun e => hN (e ▸ hp)
      exact H q (by omega) hp

theorem original : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ q : ℕ, _root_.Odd q → 1<q →
    c/(q:ℝ)^2 ≤ energy q ∧ energy q ≤ C/(q:ℝ)^2 := by
  obtain ⟨D,hD,hh⟩ := ThetaIndividualConductorEnergy.original
  obtain ⟨N,H⟩ := eventually_atTop.mp hh
  let f := fun q : ℕ => energy q*(q:ℝ)^2
  obtain ⟨a,b,ha,hb,F⟩ := finite_bounds (P:=fun q => _root_.Odd q ∧ 1<q) (f:=f)
    (fun q hp => mul_pos (positive hp.1 hp.2) (pow_pos (Nat.cast_pos.mpr hp.1.pos) _)) N
  refine ⟨min a (1/32768),max b D,lt_min ha (by norm_num),hb.trans_le (le_max_left ..),?_⟩
  intro q ho hq
  let : NeZero q := ⟨ho.pos.ne'⟩
  have hq' := pow_pos (Nat.cast_pos (α:=ℝ).mpr ho.pos) 2
  rw [div_le_iff₀ hq',le_div_iff₀ hq']
  by_cases hn : q<N
  · exact ⟨(min_le_left ..).trans (F q hn ⟨ho,hq⟩).1,((F q hn ⟨ho,hq⟩).2).trans (le_max_left ..)⟩
  · obtain ⟨hl,hu⟩ := H q (by omega) ho
    rw [←at_level] at hl hu
    have hl' : 1/32768 ≤ energy q*(q:ℝ)^2 := (div_le_iff₀ hq').mp (by simpa only [div_div] using hl)
    exact ⟨(min_le_right ..).trans hl',((le_div_iff₀ hq').mp hu).trans (le_max_right ..)⟩

#print axioms positive
#print axioms original
end
end Arxiv.«2501.03234».ThetaAllConductorEnergy
