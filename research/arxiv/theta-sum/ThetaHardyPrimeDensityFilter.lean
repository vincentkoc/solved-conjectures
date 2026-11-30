import ThetaHardyPrimeExceptionFilter

/-! The filter of sets of relative density one among primes. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPrimeDensityFilter
open ThetaPrimeDensity (primeSet)
open ThetaHardyPrimeExceptionFilter (mem)

def zeroDensity (P : ℕ → Prop) :=
  Tendsto (fun X : ℕ => ((primeSet P X).card:ℝ)/Nat.primeCounting X) atTop (𝓝 0)

lemma mono {P Q : ℕ → Prop} (h : zeroDensity Q) (sub : ∀ n,n.Prime → P n → Q n) : zeroDensity P := by
  apply squeeze_zero (fun _ => by positivity) _ h
  intro X
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (show primeSet P X⊆primeSet Q X from fun _ hit =>
    mem.mpr ⟨(mem.mp hit).1,(mem.mp hit).2.1,sub _ (mem.mp hit).2.1 (mem.mp hit).2.2⟩)

lemma union {P Q : ℕ → Prop} (a : zeroDensity P) (b : zeroDensity Q) : zeroDensity (fun p => P p ∨ Q p) := by
  have h := a.add b
  rw [zero_add] at h
  apply squeeze_zero (fun _ => by positivity) _ h
  intro X
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have sub : primeSet (fun p => P p ∨ Q p) X⊆primeSet P X ∪ primeSet Q X := by
    intro p x
    obtain ⟨le,pr,l|r⟩ := mem.mp x
    · exact mem_union_left _ (mem.mpr ⟨le,pr,l⟩)
    · exact mem_union_right _ (mem.mpr ⟨le,pr,r⟩)
  exact_mod_cast (card_le_card sub).trans (card_union_le ..)

def ordinary : Filter ℕ where
  sets := {s | zeroDensity (fun n => n∉s)}
  univ_sets := ThetaHardyPrimeExceptionFilter.density
    (ThetaHardyPrimeExceptionFilter.mono (ThetaHardyPrimeExceptionFilter.finite 0) (by simp))
  sets_of_superset := fun h i => mono h (by intro n _ z;exact fun m => z (i m))
  inter_sets := fun h k => mono (union h k) (by
    intro n _ no
    exact not_and_or.mp no)

theorem refine : ordinary≤ThetaHardyPrimeExceptionFilter.primes :=
  fun _ h => ThetaHardyPrimeExceptionFilter.density h

theorem top : Tendsto id ordinary atTop := ThetaHardyPrimeExceptionFilter.top.mono_left refine

theorem odd : ∀ᶠ p in ordinary,p.Prime ∧ p%2=1 := ThetaHardyPrimeExceptionFilter.odd.filter_mono refine

end Arxiv.«2501.03234».ThetaHardyPrimeDensityFilter
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeDensityFilter.refine
