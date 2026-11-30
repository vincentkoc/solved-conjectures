import ThetaHardyRowInteractions

/-! Package each signed Hardy row as a bounded interaction with explicit prime support. -/
noncomputable section
open Real Finset
namespace Arxiv.«2501.03234».ThetaHardyRowFactors
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyPrimeLinearization ThetaHardyUntouchedCoordinates
open ThetaHardyPowerPeriods ThetaHardyPowerTail ThetaHardyOrbitProduct ThetaHardyPrimeDamping
open ThetaHardyInteractionProduct ThetaHardyInteractionCharges ThetaHardyRowInteractions
open ThetaHardyIndependentShifts ThetaSignedExtremeSpectrum

def size (D : Finset ℕ) (t d : ℝ) (z : ℕ×ℕ) :=
  if 2≤D.card then t*(2*((D.card:ℝ)+1)*weight z^(1+d)) else 0

lemma size_nonneg (D : Finset ℕ) {t : ℝ} (ht : 0≤t) (d : ℝ) (z : ℕ×ℕ) : 0≤ size D t d z := by
  unfold size;split <;> positivity [weight_nonneg z]

def phaseError (t d : ℝ) (z : ℕ×ℕ) (x : G) (s : List Choice) := wave (t*error d z x s)-1

lemma price_bound (D : Finset ℕ) {t : ℝ} (ht : 0≤t) (d : ℝ) (z : ℕ×ℕ) (x : G)
    (s : List Choice) (len : s.length≤D.card) : ‖phaseError t d z x s‖≤ size D t d z := by
  by_cases h : 2≤D.card
  · have cap := error_bound s d z x
    have phase : ‖phaseError t d z x s‖≤t*|error d z x s| := by
      simpa [phaseError,wave,abs_mul,abs_of_nonneg ht] using close_wave (t*error d z x s) 0
    rw [size,if_pos h]
    apply phase.trans (mul_le_mul_of_nonneg_left (cap.trans _) ht)
    have wr : 0≤weight z^(1+d) := rpow_nonneg (weight_nonneg _) _
    gcongr
  · have sh : s.length≤1 := by omega
    simp [phaseError,zero_short s sh,wave,size,h]

def row (S : Finset ℕ) {t : ℝ} (ht : 0≤t) (d : ℝ) (z : ℕ×ℕ) (x : G) : Interaction where
  support := mask S z
  term := fun s => if s.length≤(mask S z).card then phaseError t d z x s else 0
  size := size (mask S z) t d z
  nonneg := size_nonneg _ ht d z
  bounded := by
    intro s
    split
    next h => exact price_bound _ ht d z x s h
    next => simpa using size_nonneg (mask S z) ht d z

lemma retained_map (D : Finset ℕ) (s : List Choice) :
    (retained D s).map Choice.prime=(s.map Choice.prime).filter (fun p => p∈D) := by
  induction s with
  | nil => rfl
  | cons c s ih => by_cases h : c.prime∈D <;> simp [retained,h] at ih ⊢ <;> exact ih

lemma length_ok (D : Finset ℕ) (s : List Choice) (hn : (s.map Choice.prime).Nodup) :
    (retained D s).length≤D.card := by
  let L := (s.map Choice.prime).filter (fun p => p∈D)
  have nd : L.Nodup := hn.filter _
  have sub : L.toFinset⊆D := by
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup nd] at le
  have eq := congrArg List.length (retained_map D s)
  simp only [List.length_map] at eq
  exact eq ▸ le

theorem factor_eq (S : Finset ℕ) {t : ℝ} (ht : 0≤t) (d : ℝ) (z : ℕ×ℕ) (x : G)
    (s : List Choice) (hn : (s.map Choice.prime).Nodup) (hs : ∀ c∈s,c.prime∈S) :
    factor (row S ht d z x) s=wave (t*error d z x s) := by
  have su := support_error (mask S z) s z (fun c hc h g => h (mem_filter.mpr ⟨hs c hc,g⟩)) d x
  simp only [factor,row,if_pos (length_ok _ s hn),phaseError,←su]
  ring

#print axioms factor_eq
end Arxiv.«2501.03234».ThetaHardyRowFactors
