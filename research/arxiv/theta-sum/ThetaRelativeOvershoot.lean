import ThetaPrefixVariationOrder

/-! A relative-accuracy characterization of linear signed overshoot. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaRelativeOvershoot
open ThetaPrefixVariationOrder ThetaSignedRowRemainder

def part (p s t : ℕ) := remainder p s (fun _ => t)
def ratio (p t : ℕ) := part p 1 t / part p 0 t
def Linear : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → Odd p →
  ∀ t : ℕ, t*t ≤ p → part p 1 t-part p 0 t ≤ C*p
def Relative : Prop := ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
  ∀ t : ℕ, t*t ≤ p → ratio p t ≤ 1+D/scale p

lemma size {p : ℕ} (hprime : p.Prime) (ho : Odd p) (s t : ℕ) : part p s t ≤ 14*p*scale p := by
  let : Fact p.Prime := ⟨hprime⟩
  exact upper (Nat.odd_iff.mp ho) s _

theorem baseline : ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → ∀ t : ℕ, t*t ≤ p →
    (p : ℝ)*scale p/49152 ≤ part p 0 t ∧ 0 < part p 0 t := by
  filter_upwards [both_sides] with p h hp ho t ht
  have hl := (h hp ho 0 (by norm_num) (fun _ => t) (fun _ _ => ht)).1
  have hpos := (Nat.cast_pos.mpr hp.pos : (0 : ℝ) < p)
  have hs := scale_one hp.pos
  exact ⟨hl,lt_of_lt_of_le (by positivity : 0 < (p : ℝ)*scale p/49152) hl⟩

theorem loss_of_ratio {p t : ℕ} (hp : p.Prime) (ho : Odd p) (hb : 0 < part p 0 t)
    {B : ℝ} (hB : 0 ≤ B) (h : ratio p t ≤ 1+B/scale p) :
    part p 1 t-part p 0 t ≤ 14*B*p := by
  have hs := (zero_lt_one.trans_le (scale_one hp.pos))
  have hh := (div_le_iff₀ hb).mp h
  have hu := size hp ho 0 t
  have hh' := mul_le_mul_of_nonneg_left hu (div_nonneg hB hs.le)
  have hmul : B/scale p*(14*p*scale p)=14*B*p := by field_simp
  rw [hmul] at hh'
  linarith only [hh,hh']

theorem iff_relative : Linear ↔ Relative := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨49152*C,by positivity,?_⟩
    filter_upwards [baseline] with p hb hp ho t ht
    obtain ⟨hm,hpos⟩ := hb hp ho t ht
    have hl := h p hp ho t ht
    have hs := zero_lt_one.trans_le (scale_one hp.pos)
    have hbig := mul_le_mul_of_nonneg_left hm hC
    have he : C*p ≤ 49152*C/scale p*part p 0 t := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hs]
      nlinarith only [hbig]
    unfold ratio
    rw [div_le_iff₀ hpos,add_mul,one_mul]
    linarith
  · rintro ⟨D,hD,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and baseline)
    let B := 14*scale (N+1)
    have hB : 0 ≤ B := by unfold B scale; positivity
    refine ⟨14*D+B,by positivity,?_⟩
    intro p hp ho t ht
    have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    by_cases hn : N ≤ p
    · have he := loss_of_ratio hp ho ((hN p hn).2 hp ho t ht).2 hD ((hN p hn).1 hp ho t ht)
      nlinarith only [he,mul_nonneg hB hpos.le]
    · have hlog := Real.log_le_log hpos (show (p : ℝ) ≤ (N+1 : ℕ) by exact_mod_cast (show p ≤ N+1 by omega))
      have hscale : scale p ≤ scale (N+1) := pow_le_pow_left₀
        (by linarith only [log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.pos)] : 0 ≤ 1+log p)
        (add_le_add_right hlog 1) 2
      have hhi := size hp ho 1 t
      have hlo : 0 ≤ part p 0 t := by
        unfold part remainder variation
        exact sum_nonneg fun _ _ => le_max_right _ _
      dsimp [B]
      nlinarith only [hhi,hlo,mul_le_mul_of_nonneg_right hscale hpos.le,mul_nonneg hD hpos.le]

#print axioms loss_of_ratio
#print axioms iff_relative
end Arxiv.«2501.03234».ThetaRelativeOvershoot
