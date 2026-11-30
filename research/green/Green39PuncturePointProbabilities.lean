import Green39LocalObstructionMoments
import Green39UntrimmedPunctureCounts
import Green51UniformPoissonInversion

/-! # Point probabilities for obstruction counts on uniform composition samples -/

open Filter Real Finset Green39TrimmedTupleBounds Green39LocalObstructionMoments
open Green39SpacingSampleTrim Green39HoleGapMarginal Green51BalancedOmissions
open scoped Classical Topology

namespace Green39PuncturePointProbabilities

noncomputable abbrev profiles (k n : ℕ) := ↥(samples (Fin k) n)
noncomputable def marked (k n m t : ℕ) (f : profiles k n) :=
  (trim (finRotate k) (keys (finRotate k) m t f.1)).card

theorem size (k n : ℕ) : (samples (Fin k) n).card=tail k n 0 := by
  simp [samples,tail,card_finsuppAntidiag_nat_eq_choose]

theorem sample_moment (k n m t j : ℕ) :
    finite_mean (fun f : profiles k n => ((marked k n m t f).choose j:ℝ)) =
      moment (finRotate k) n m t j := by
  unfold finite_mean moment
  rw [Fintype.card_coe,size,Fintype.card_fin]
  congr 1
  exact sum_attach (samples (Fin k) n) (fun f => (((trim (finRotate k) (keys (finRotate k) m t f)).card.choose j):ℝ))

theorem trimmed (k n m t : ℕ → ℕ) {rate : ℝ}
    (mom : ∀ j, Tendsto (fun u => moment (finRotate (k u)) (n u) (m u) (t u) j)
      atTop (𝓝 (rate^j/j.factorial))) (b : ℕ) :
    Tendsto (fun u => event_mean (fun f : profiles (k u) (n u) =>
      marked (k u) (n u) (m u) (t u) f=b)) atTop (𝓝 (rate^b/b.factorial*exp (-rate))) := by
  apply point_law_of_moments (fun u => marked (k u) (n u) (m u) (t u)) rate _ b
  simpa only [sample_moment] using mom

noncomputable def frequency {X : Type*} (W : Finset X) (P : X → Prop) : ℝ :=
  ((W.filter P).card:ℝ)/W.card

theorem read_event {X : Type*} (W : Finset X) (P : X → Prop) :
    event_mean (fun x : W => P x.1) = frequency W P := by
  unfold event_mean finite_mean frequency
  rw [Fintype.card_coe]
  congr 1
  change (∑ x ∈ W.attach, if P x.1 then (1:ℝ) else 0)=_
  rw [sum_attach W (fun x => if P x then (1:ℝ) else 0),sum_boole]

theorem raw_error (k n m t : ℕ) (large : 3 ≤ k)
    (one : ∀ i : Fin k, i ≠ finRotate k i) (two : ∀ i : Fin k, i ≠ finRotate k (finRotate k i))
    (inside : t < m) (b : ℕ) :
    |frequency (samples (Fin k) n) (fun f => (keys (finRotate k) m t f).card=b) -
      event_mean (fun f : profiles k n => marked k n m t f=b)| ≤
      (k:ℝ)*adjacent k n m t 1/(tail k n 0:ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  let W := samples (Fin k) n
  let R := keys (finRotate k) m t
  let T := fun f => trim (finRotate k) (R f)
  change |frequency W (fun f => (R f).card=b)-event_mean (fun f : W => (T f.1).card=b)| ≤ _
  rw [read_event W (fun f => (T f).card=b)]
  unfold frequency
  rw [←sub_div,abs_div,abs_of_nonneg (show 0 ≤ (W.card:ℝ) from Nat.cast_nonneg _)]
  have diff := Green39UntrimmedPunctureCounts.event_error W R T (fun S => S.card=b)
  have bad := Green39UntrimmedPunctureCounts.mismatch (finRotate k) one two (n:=n) inside
  rw [Fintype.card_fin] at bad
  change ((W.filter fun f => R f ≠ T f).card) ≤ _ at bad
  have den : W.card=tail k n 0 := size ..
  rw [den]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact diff.trans (by exact_mod_cast bad)

#print axioms sample_moment
#print axioms trimmed
#print axioms read_event
#print axioms raw_error

end Green39PuncturePointProbabilities
