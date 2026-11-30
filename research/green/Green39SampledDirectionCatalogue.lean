import Green39DirectionListAverage
import Green39MenuMissThreshold
import Green39AdaptiveProgressionThreshold

/-! # The exact law of sampling a catalogue of nonzero progression directions -/

open Finset Real Green39AdaptiveProgressionFraction Green39DirectionFrequency
open Green39DirectedGapMarks Green39ExceptionalWindowPairs Green39IndependentSliceProbability
open Green39BurntgogiSlice Green39SliceExtensions Green39DirectionListAverage
open scoped Classical Pointwise

namespace Green39SampledDirectionCatalogue

variable {p : ℕ} [Fact p.Prime]

abbrev Dir (p : ℕ) [Fact p.Prime] := ↥(directions p)

instance : Nonempty (Dir p) := ⟨⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩⟩

noncomputable def goodDirs (m : ℕ) (A : Finset (ZMod p)) : Finset (Dir p) :=
  univ.filter fun d => A+progression d.val m=univ

theorem good_fraction (m : ℕ) (A : Finset (ZMod p)) :
    ((goodDirs m A).card:ℝ)/(Fintype.card (Dir p):ℝ)=covers m A := by
  unfold goodDirs covers hits
  have counted := Green39MenuMissThreshold.indicator (univ : Finset (Dir p))
    (fun d => A+progression d.val m=univ)
  have ordered := sum_coe_sort (directions p) (fun d : ZMod p => Green39IndependentHitting.mark (A+progression d m=univ))
  convert congrArg₂ (fun x y : ℝ => x/y) (counted.symm.trans ordered)
    (congrArg (Nat.cast (R:=ℝ)) (Fintype.card_coe (directions p))) using 1; congr!

theorem covers_unit (m : ℕ) (A : Finset (ZMod p)) : 0≤covers m A ∧ covers m A≤1 := by
  rw [←good_fraction]
  have pos : (0:ℝ)<Fintype.card (Dir p) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Dir p))
  exact ⟨by positivity,(div_le_one pos).mpr (by exact_mod_cast (card_le_univ (goodDirs m A)))⟩

def fails {n : ℕ} (f : Fin n → Dir p) (m : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∀ i,A+progression (f i).val m≠univ

noncomputable def averageMiss (p : ℕ) [Fact p.Prime] (k m n : ℕ) : ℝ :=
  mean (univ : Finset (Fin n → Dir p)) (fun f => chance (fails f m) k)

theorem missed_count (k m : ℕ) {n : ℕ} (f : Fin n → Dir p) :
    missed ((univ : Finset (ZMod p)).powersetCard k) (goodDirs m) f=(good (fails f m) k).card := by
  unfold missed good
  congr 1
  ext A
  simp only [mem_filter,goodDirs,mem_univ,true_and,fails]

theorem average_formula (k m n : ℕ) : averageMiss p k m n =
    sliceMean (univ : Finset (ZMod p)) k (fun A => (1-covers m A)^n) := by
  classical
  let S := (univ : Finset (ZMod p)).powersetCard k
  let N : ℝ := Fintype.card (Dir p)
  have total' := total S (goodDirs m) n
  simp only [good_fraction,←sum_mul] at total'
  simp_rw [show ∀ f : Fin n → Dir p,missed S (goodDirs m) f=(good (fails f m) k).card from missed_count k m] at total'
  unfold averageMiss mean sliceMean mean chance
  rw [←sum_div,total']
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,card_powersetCard]
  change (_*N^n/_)/N^n=_
  have np : 0<N := by dsimp [N];exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Dir p))
  field_simp [np.ne'];rfl

theorem bounds {k m n : ℕ} (fit : k≤p) {x : ℝ} (xp : 0≤x) (x1 : x≤1) :
    let q := chance (fun A : Finset (ZMod p) => x≤covers m A) k
    (1-x)^n-q ≤ averageMiss p k m n ∧ averageMiss p k m n ≤ (1-x)^n+(1-q) := by
  have present : ((univ : Finset (ZMod p)).powersetCard k).Nonempty :=
    powersetCard_nonempty.mpr (by simpa [ZMod.card])
  have h := Green39MenuMissThreshold.sandwich _ present (covers (p:=p) m) (fun A _ => covers_unit m A) xp x1 n
  rw [average_formula]
  simpa only [chance,good,card_powersetCard,card_univ,sliceMean] using h

#print axioms average_formula
#print axioms bounds

end Green39SampledDirectionCatalogue
