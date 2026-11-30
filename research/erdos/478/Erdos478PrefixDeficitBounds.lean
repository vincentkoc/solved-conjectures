import Erdos478OrderedGapWindows
import Erdos478SelectedPrefixEntropy

/-! The optional-prefix bound for distinct repeated upper endpoints and the
omitted nonzero residues of the canonical factorial image. -/

namespace Erdos478.StoppedGaps
open Finset Filter Topology GapSieve GapDensity GapBands RootMoments
open scoped Classical
noncomputable section

def missing (p : ℕ) := p-1-((Ico 1 p).image (fun j => j.factorial%p)).card

theorem endpoints_le_missing (s : Finset Nat.Primes) (p : ℕ) : (joined s p).card≤missing p := by
  have h := joined_deficit s p
  dsimp [missing]
  omega

def prefixFailure (f : Schedule) (q : Selection) (a : ℝ) (m T p : ℕ) : Prop :=
  let x := endpointHistory f p
  ∃ n ≤ T, m ≤ selectedNumber q x n ∧
    (((joined (chosenLengths f q x n) p).card : ℝ) ≤ a*(selectedNumber q x n : ℝ) ∨
      (missing p : ℝ) ≤ a*(selectedNumber q x n : ℝ))

theorem finite_exception_upper (pit : DegreeOnePrimeIdealTheorem) (P Q : ℕ → Prop)
    (B : ℕ) (imp : ∀ p>B, p.Prime → P p → Q p) {c : ℝ}
    (freq : ∀ ε>0, ∀ᶠ X : ℕ in atTop, fraction X Q<c+ε) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, fraction X P<c+ε := by
  let V (p : ℕ) := B<p ∧ P p
  let mark (F : ℕ → Prop) (p : ℕ) : ℝ := if F p then 1 else 0
  let A := countingAverage pit
  have small := A.finite_change (a:=mark P) (b:=mark V) B (by
    intro p hp _
    simp only [mark,V,hp,true_and])
  have lim : Tendsto (fun X => fraction X P - fraction X V) atTop (𝓝 0) := by
    apply small.congr
    intro X
    exact congrArg₂ (· - ·)
      (@ordinary_eq X P (fun p => Classical.propDecidable (P p)))
      (@ordinary_eq X V (fun p => Classical.propDecidable (V p)))
  have comp (X : ℕ) : fraction X V≤fraction X Q := by
    rw [←ordinary_eq X V,←ordinary_eq X Q]
    apply A.mono
    intro p pp
    by_cases v : V p
    · simp [v,imp p v.1 pp v.2]
    · rw [if_neg v]
      split_ifs <;> norm_num
  filter_upwards [lim.eventually_lt_const (half_pos he),freq (ε/2) (half_pos he)] with X h1 h2
  have h3 := comp X
  linarith

theorem physical_prefix_frequency (pit : DegreeOnePrimeIdealTheorem) (f : Schedule) (T : ℕ)
    (ord : ordered f T) (obs : ∀ i<T, obstructed (f i).val)
    (q : Selection) (pred : selectedOnPast q) {a t d : ℝ}
    (ht : 0≤t) (hd : 0≤d) (rate : d≤tiltRate a t) (m : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, fraction X (prefixFailure f q a m T) < Real.exp (-d*m)+ε := by
  obtain ⟨B,exactCount⟩ := every_prefix_exact f T ord
  apply finite_exception_upper pit _ (fun p => shortfall q a m (endpointHistory f p) T) B _ _ he
  · intro p hp pp hit
    obtain ⟨n,hn,large,low⟩ := hit
    have eq := (exactCount p hp pp q n hn).1
    refine ⟨n,hn,large,?_⟩
    rcases low with low|low
    · simpa only [eq] using low
    · apply le_trans _ low
      exact_mod_cast eq ▸ endpoints_le_missing (chosenLengths f q (endpointHistory f p) n) p
  · exact fun e ep => shortfall_frequency pit f T ord obs q pred ht hd rate m ep

theorem physical_entropy_frequency (pit : DegreeOnePrimeIdealTheorem) (f : Schedule) (T : ℕ)
    (ord : ordered f T) (obs : ∀ i<T, obstructed (f i).val)
    (q : Selection) (pred : selectedOnPast q) {a : ℝ} (pa : 0<a) (ha : a≤1)
    (m : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, fraction X (prefixFailure f q a m T) < Real.exp (-binaryRate a*m)+ε :=
  physical_prefix_frequency pit f T ord obs q pred (optimal_nonnegative pa ha) (binary_nonnegative pa ha)
    (optimal_rate pa ha).ge m he

#print axioms missing
#print axioms endpoints_le_missing
#print axioms prefixFailure
#print axioms finite_exception_upper
#print axioms physical_prefix_frequency
#print axioms physical_entropy_frequency
end
end Erdos478.StoppedGaps
