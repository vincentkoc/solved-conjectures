import CarmichaelTotientProgressionMass

/-! # Uniform loss for missing prime powers in translated intervals -/

open Finset Real Filter
namespace CarmichaelTotient.LocalMultiplicities

noncomputable def level (p H : ℕ) : ℕ := ⌊log (log H)/(4*p)⌋₊

def missing (D A H : ℕ) : Finset ℕ :=
  (interval A H).filter (fun n ↦ ¬D ∣ n.totient)

theorem single_loss {p : ℕ} (prime : p.Prime) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℕ,
      ((missing (p^level p H) A H).card:ℝ)*log (log H) ≤ 104*p*H := by
  filter_upwards [progression_supply prime,loglog_growth.eventually_ge_atTop 0] with H supply un A
  let S := progression p (FeitThompsonPrimeConjecture.PrimeRows.cutoff 1 H)
  obtain ⟨m1,lower,size⟩ := supply
  change 1 ≤ mass S at m1
  change log (log H) ≤ 2*(p:ℝ)*mass S at lower
  change (S.card:ℝ)^2 ≤ 4*H at size
  have pp : (0:ℝ)<p := by exact_mod_cast prime.pos
  have r : (0:ℝ) < 4*p := by positivity
  have cut : (level p H:ℝ) ≤ mass S/2 := by
    refine (Nat.floor_le (div_nonneg un r.le)).trans ?_
    apply (div_le_iff₀ r).mpr
    linarith
  let E := missing (p^level p H) A H
  have v := prime_power_exceptions A H p (level p H) S
    (fun q hq ↦ (mem_filter.mp hq).2.1) (fun q hq ↦ (mem_filter.mp hq).2.2) cut
  change (E.card:ℝ)*(mass S/2)^2 ≤ H*mass S+3*(S.card:ℝ)^2 at v
  have hm : 0 < mass S := by linarith
  have upper : ((E.card:ℝ)*mass S)*mass S ≤ (52*H)*mass S := by
    nlinarith only [v,size,mul_le_mul_of_nonneg_left m1 (Nat.cast_nonneg (α:=ℝ) H)]
  have simple := (mul_le_mul_iff_left₀ hm).mp upper
  change (E.card:ℝ)*log (log H) ≤ _
  calc
    _ ≤ E.card*(2*(p:ℝ)*mass S) := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg _)
    _ = (2*p)*((E.card:ℝ)*mass S) := by ring
    _ ≤ (2*p)*(52*(H:ℝ)) := mul_le_mul_of_nonneg_left simple (by positivity)
    _ = _ := by ring

def modulus (T : Finset ℕ) (v : ℕ → ℕ) : ℕ := ∏ p ∈ T, p^(v p)

theorem missing_union (T : Finset ℕ) (v : ℕ → ℕ) (A H : ℕ) (pr : ∀ p ∈ T, p.Prime) :
    missing (modulus T v) A H ⊆ T.biUnion (fun p ↦ missing (p^(v p)) A H) := by
  intro n hn
  obtain ⟨mem,fail⟩ := mem_filter.mp hn
  by_contra! outside
  apply fail
  apply combined_dvd pr
  intro p hp
  by_contra! bad
  exact outside (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem,bad⟩⟩)

theorem combined_loss (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℕ,
      ((missing (modulus T (level · H)) A H).card:ℝ)*log (log H) ≤
        (∑ p ∈ T, 104*(p:ℝ))*H := by
  have all := (eventually_all_finset T).mpr (fun p hp ↦ single_loss (pr p hp))
  filter_upwards [all,loglog_growth.eventually_ge_atTop 0] with H each un A
  let M := fun p ↦ missing (p^level p H) A H
  have inc := (card_le_card (missing_union T (level · H) A H pr)).trans card_biUnion_le
  have realInc : ((missing (modulus T (level · H)) A H).card:ℝ) ≤ ∑ p ∈ T,((M p).card:ℝ) := by
    exact_mod_cast inc
  apply (mul_le_mul_of_nonneg_right realInc un).trans
  simp only [sum_mul]
  exact sum_le_sum (fun p hp ↦ each p hp A)

end CarmichaelTotient.LocalMultiplicities

#print axioms CarmichaelTotient.LocalMultiplicities.single_loss
#print axioms CarmichaelTotient.LocalMultiplicities.missing_union
#print axioms CarmichaelTotient.LocalMultiplicities.combined_loss
