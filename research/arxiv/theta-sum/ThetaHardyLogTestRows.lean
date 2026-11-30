import ThetaHardyLogTestBound

/-! The finite signed log-height measure uses the canonical even rows and their original signs. -/
noncomputable section
open Real Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyLogTestRows
open ThetaHardyUniformLogSpectrum (slice)
open ThetaSignedRowRemainder (evenRows)
open ThetaHardySignedTailApproximation (signedRows)
open ThetaHardyLogHeightAbel (tail)
open ThetaHardyPrimeExceptionFilter

def rows (p : ℕ) := (evenRows p).filter fun h => (p:ℝ)^(1/2:ℝ)< |(S' h p:ℝ)| ∧ |(S' h p:ℝ)|≤p
def coord (p h : ℕ) := log |(S' h p:ℝ)|/log p
def weight (p h : ℕ) := (S' h p:ℝ)/((p:ℝ)*log p)
def test (p : ℕ) (f : ℝ → ℝ) := ∑ h∈rows p,weight p h*f (coord p h)

lemma coord_lt {p h : ℕ} (hp : 1<(p:ℝ)) (pos : 0< |(S' h p:ℝ)|) (t : ℝ) :
    t<coord p h ↔ (p:ℝ)^t< |(S' h p:ℝ)| := by
  rw [coord,lt_div_iff₀ (log_pos hp),rpow_lt_iff_lt_log (by linarith) pos]

lemma inside {p h : ℕ} (hp : 1<(p:ℝ)) (mem : h∈rows p) : coord p h∈Set.Ioc (1/2:ℝ) 1 := by
  obtain ⟨_,lo,hi⟩ := mem_filter.mp mem
  have pos := (rpow_pos_of_pos (lt_trans zero_lt_one hp) (1/2:ℝ)).trans lo
  refine ⟨(coord_lt hp pos _).mpr lo,?_⟩
  rw [coord,div_le_iff₀ (log_pos hp),one_mul]
  exact log_le_log pos hi

theorem tail_original {p : ℕ} (hp : 1<(p:ℝ)) {t : ℝ} (half : 1/2≤t) :
    tail (rows p) (coord p) (weight p) t=slice p ((p:ℝ)^t) p/((p:ℝ)*log p) := by
  classical
  have lift := rpow_le_rpow_of_exponent_le hp.le half
  have eq : (rows p).filter (fun h => t<coord p h) =
      (evenRows p).filter (fun h => (p:ℝ)^t< |(S' h p:ℝ)| ∧ |(S' h p:ℝ)|≤p) := by
    ext h
    simp only [rows,mem_filter]
    constructor
    · rintro ⟨⟨m,l,r⟩,z⟩
      exact ⟨m,(coord_lt hp ((rpow_pos_of_pos (zero_lt_one.trans hp) _).trans l) _).mp z,r⟩
    · rintro ⟨m,l,r⟩
      exact ⟨⟨m,lift.trans_lt l,r⟩,(coord_lt hp ((rpow_pos_of_pos (zero_lt_one.trans hp) _).trans l) _).mpr l⟩
  rw [tail,←sum_filter,eq,ThetaHardyUniformLogSpectrum.slice,signedRows,sum_div]
  rfl

theorem discrepancy {δ : ℝ} (positive : 0<δ) :
    ∀ᶠ p : ℕ in primes,∀ t∈Set.Icc (1/2:ℝ) 1,
      |tail (rows p) (coord p) (weight p) t-(1-t)/2|≤δ := by
  have good := ThetaHardyUniformLogSpectrum.exponents positive
  have ok : ∀ᶠ p : ℕ in primes,¬∃ u v : ℝ,1/2≤u ∧ u≤v ∧ v≤1 ∧
    (δ≤|slice p ((p:ℝ)^u) ((p:ℝ)^v)/((p:ℝ)*log p)-(v-u)/2| ∨
     δ≤|((S p:ℝ)-slice p ((p:ℝ)^u) ((p:ℝ)^v))/((p:ℝ)*log p)-(1-(v-u))/2|) :=
    show thin _ from mono good (fun _ _ h => Classical.not_not.mp h)
  filter_upwards [ok,odd] with p g pr t tm
  rw [tail_original (by exact_mod_cast pr.1.one_lt) tm.1]
  apply le_of_lt
  exact lt_of_not_ge fun h => g ⟨t,1,tm.1,tm.2,le_rfl,Or.inl (by simpa only [rpow_one] using h)⟩

end Arxiv.«2501.03234».ThetaHardyLogTestRows
#print axioms Arxiv.«2501.03234».ThetaHardyLogTestRows.tail_original
#print axioms Arxiv.«2501.03234».ThetaHardyLogTestRows.discrepancy
