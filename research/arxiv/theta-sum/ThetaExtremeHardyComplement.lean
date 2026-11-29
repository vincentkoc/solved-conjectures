import ThetaExtremeHardyProgressions
import ThetaPrimeProgressions

/-! Divergent prime reciprocal mass with a prescribed signed extreme subtotal and a large positive total. -/
noncomputable section
open Finset Filter Real
namespace Arxiv.«2501.03234».ThetaExtremeHardyComplement
open ThetaExtremeHardyProgressions ThetaHardyExtremeCutoff ThetaSignedExtremeSpectrum
open ThetaPrimeProgressions ThetaSignedRowRemainder

def remainder (p H : ℕ) : ℝ := ∑ h ∈ evenRows p \ extreme p H, (S' h p : ℝ)

theorem partition {p : ℕ} [Fact p.Prime] (hp : p%2=1) (H : ℕ) :
    remainder p H + observed p H = (S p : ℝ) := by
  rw [ThetaEvenRowTransfer.original hp,Int.cast_sum]
  exact sum_sdiff (filter_subset _ _)

def good (B ε : ℝ) (H : ℕ) (neg : Bool) (p : ℕ) : Prop :=
  p ≡ residue H neg [MOD modulus H] ∧ p%8=1 ∧
  |(S p : ℝ)/((p : ℝ)*log p)-1/2|<ε ∧
  B*p < (if neg then -observed p H else observed p H) ∧
  (neg=true → (1/2-ε)*(p : ℝ)*log p+B*p < remainder p H)

theorem joint_mass (B : ℝ) : ∃ H : ℕ, 0<H ∧ ∀ (neg : Bool) {ε : ℝ}, 0<ε →
    ¬Summable (primeRecip (good B ε H neg)) := by
  classical
  obtain ⟨H,hH,h⟩ := oscillation B
  refine ⟨H,hH,?_⟩
  intro neg ε hε hs
  have hd : 0<oddProduct H := by have := product_odd H;omega
  let : NeZero (modulus H) := ⟨by unfold modulus;positivity⟩
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (coprime H neg)
  apply nonsummable_good_class (q:=modulus H) hu hε
  apply hs.congr_atTop
  filter_upwards [(h neg).1] with p he
  unfold primeRecip
  congr 1
  apply propext
  constructor
  · rintro ⟨hp,hc,h8,hr,_⟩
    exact ⟨hp,(ZMod.natCast_eq_natCast_iff ..).mpr hc,hr⟩
  · rintro ⟨hp,hc,hr⟩
    have hc' := (ZMod.natCast_eq_natCast_iff ..).mp hc
    obtain ⟨h8,hB⟩ := he hp hc'
    refine ⟨hp,hc',h8,hr,hB,?_⟩
    rintro rfl
    simp only [if_true] at hB
    have hpos : 0 < (p : ℝ)*log p :=
      mul_pos (Nat.cast_pos.mpr hp.pos) (log_pos (by exact_mod_cast hp.one_lt))
    have hlow : 1/2-ε < (S p : ℝ)/((p : ℝ)*log p) := by linarith [(abs_lt.mp hr).1]
    let : Fact p.Prime := ⟨hp⟩
    have hpart := partition (p:=p) (by omega) H
    linarith only [hB,hpart,(lt_div_iff₀ hpos).mp hlow,
      mul_assoc (1/2-ε) (p : ℝ) (log p)]

theorem joint_primes (B : ℝ) : ∃ H : ℕ, 0<H ∧ ∀ (neg : Bool) {ε : ℝ}, 0<ε →
    ∀ N : ℕ, ∃ p>N, p.Prime ∧ good B ε H neg p := by
  classical
  obtain ⟨H,hH,h⟩ := joint_mass B
  refine ⟨H,hH,?_⟩
  intro neg ε hε N
  by_contra hnone
  apply h neg hε
  apply (hasSum_sum_of_ne_finset_zero (s:=range (N+1)) ?_).summable
  intro p hp
  have hN : N<p := by simp only [mem_range] at hp;omega
  exact if_neg (fun he => hnone ⟨p,hN,he⟩)

#print axioms partition
#print axioms joint_mass
#print axioms joint_primes
end Arxiv.«2501.03234».ThetaExtremeHardyComplement
