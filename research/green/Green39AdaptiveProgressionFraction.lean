import Green39CriticalWindowError
import Green39SampleSizeDeviation
import Green39ProgressionSliceSandwich

/-! # Mean-square error for genuine covers by progression directions -/

open Finset Real Green39DirectedGapMarks Green39DirectionFrequency Green39DirectionVacancyMoments
open Green39CriticalWindowError Green39SampleSizeDeviation Green39ProgressionDirectionVariance
open Green39ExceptionalWindowPairs Green39WeightedSubsetAverage Green39ForcedBernoulliSampling
open Green39IndependentHitting
open scoped Classical Pointwise

namespace Green39AdaptiveProgressionFraction

variable {p : ℕ} [Fact p.Prime]

noncomputable def covers (m : ℕ) (A : Finset (ZMod p)) : ℝ :=
  hits (directions p) (fun d S => S+progression d m=univ) A/(directions p).card

theorem mono (m : ℕ) {A B : Finset (ZMod p)} (inc : A⊆B) : covers m A≤covers m B := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum;intro d hd
  by_cases yes : A+progression d m=univ
  · have win : B+progression d m=univ := eq_univ_of_forall fun x =>
      (add_subset_add inc (Subset.rfl : progression d m⊆progression d m)) (yes ▸ mem_univ x)
    simp [Green39IndependentHitting.mark,yes,win]
  · simpa [Green39IndependentHitting.mark,yes] using nonneg_mark (B+progression d m=univ)

theorem physical_fraction (m : ℕ) {A : Finset (ZMod p)} (yes : A.Nonempty) :
    fraction m A=covers m A := by
  unfold fraction covers
  congr 1
  apply sum_congr rfl;intro d hd
  rw [physical (mem_erase.mp hd).1 yes]

theorem empty (m : ℕ) : covers (p:=p) m ∅=0 := by
  have nz : (∅ : Finset (ZMod p))≠univ := Ne.symm univ_nonempty.ne_empty
  simp [covers,hits,Green39IndependentHitting.mark,nz]

theorem mean_square {k m J : ℕ} (j2 : 2≤J) (size : J^8≤k) (np : k^2≤p) (room : m<p)
    (budget : m≤J*k) {s t : ℝ} (norm : s+t=1) (sp : 0<s) (tp : 0 ≤ t)
    (low : (k:ℝ)/2≤p*s) (high : s*k≤2) (rj : p*(s*t^m)≤J) :
    avg s t univ (fun A : Finset (ZMod p) => (covers m A-law p m s t)^2) ≤ 166/(J:ℝ)^2 := by
  let g := law p m s t
  let V := (univ : Finset (ZMod p))
  let N := (p:ℝ)*s
  have pn := (Fact.out : p.Prime).pos
  have npos : 0<N := mul_pos (by exact_mod_cast pn) sp
  have jpos : 0<(J:ℝ) := by exact_mod_cast (show 0<J by omega)
  have known := variance_bound j2 size np room budget norm sp tp low high rj
  have comparison (A : Finset (ZMod p)) (_ : A⊆V) : (covers m A-g)^2 ≤
      1*(fraction m A-g)^2+1*Green39IndependentHitting.mark (A=∅) := by
    by_cases yes : A.Nonempty
    · simp [physical_fraction m yes,Green39IndependentHitting.mark,yes.ne_empty]
    · rw [not_nonempty_iff_eq_empty.mp yes,empty]
      have gp : 0≤g := (exp_pos _).le
      have g1 : g≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have sq := sq_nonneg (fraction (p:=p) m ∅-g)
      simp only [zero_sub,neg_sq,one_mul,Green39IndependentHitting.mark,if_true]
      nlinarith only [sq,gp,g1,mul_le_mul_of_nonneg_left g1 gp]
  have sum := avg_mono sp.le tp V comparison
  rw [linear,one_mul,one_mul] at sum
  have tail := squared_tail norm sp.le tp V (·=∅) N (by
    intro A _ eq;subst A;simp [V,N,ZMod.card])
  have Vsize : V.card=p := by simp [V,ZMod.card]
  rw [Vsize] at tail
  have t1 : t≤1 := by linarith
  have jk : J^2≤k := (Nat.pow_le_pow_right (by omega : 0<J) (by decide : 2≤8)).trans size
  have kj : (J:ℝ)^2≤k := by exact_mod_cast jk
  have bad : avg s t V (fun A : Finset (ZMod p) => Green39IndependentHitting.mark (A=∅))≤2/(J:ℝ)^2 := by
    have short : N^2*_≤N := tail.trans (by simpa [N] using mul_le_mul_of_nonneg_left t1 npos.le)
    have rat : avg s t V (fun A : Finset (ZMod p) => Green39IndependentHitting.mark (A=∅))≤N/N^2 :=
      (le_div_iff₀ (sq_pos_of_pos npos)).mpr (by rw [mul_comm];exact short)
    apply rat.trans
    apply (div_le_div_iff₀ (sq_pos_of_pos npos) (sq_pos_of_pos jpos)).mpr
    change (k:ℝ)/2≤N at low
    nlinarith only [mul_le_mul_of_nonneg_left kj npos.le,mul_le_mul_of_nonneg_left low npos.le]
  exact sum.trans ((add_le_add known bad).trans_eq (by ring))

#print axioms mono
#print axioms mean_square

end Green39AdaptiveProgressionFraction
