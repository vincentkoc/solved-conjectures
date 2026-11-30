import Green39PairedAvoidanceCounts
import Green39VacancyMoments
import Green39FixedTemplateMeans

/-!
# A finite vacancy variance bound in prime cyclic groups

The excess second moment of the number of holes is bounded in terms of its exact mean.
-/

open Finset Green39BurntgogiSlice Green39FixedTemplateMeans Green39PairedAvoidanceCounts
open scoped Pointwise Classical

namespace Green39PrimeVacancyVariance

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

noncomputable def meanCount (p m k : ℕ) : ℝ := (p:ℝ)*(p-m).choose k/p.choose k

noncomputable def scale (p m k : ℕ) : ℝ := 1+2*((p-m-k:ℕ):ℝ)/((k:ℝ)+1)

theorem exact_mean {p : ℕ} [NeZero p] (T : Finset (ZMod p)) (k : ℕ) :
    sliceMean univ k (holes T) = meanCount p T.card k := by
  unfold sliceMean mean meanCount holes
  rw [card_powersetCard, card_univ, ZMod.card, ← Nat.cast_sum]
  rw [Green39VacancyMoments.first, ZMod.card, Nat.cast_mul]

theorem second_bound {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (fit : 2*T.card≤p)
    (k : ℕ) (room : k≤p-T.card) :
    sliceMean univ k (fun A => (holes T A)^2) ≤
      meanCount p T.card k*(meanCount p T.card k+scale p T.card k) := by
  classical
  let m := T.card
  let N := (p.choose k:ℝ)
  let H := ((p-m).choose k:ℝ)
  let B := ((p-2*m).choose k:ℝ)
  let S := ((p-m).choose (k+1):ℝ)
  have kn : k≤p := by omega
  have np : 0<N := by dsimp [N];exact_mod_cast Nat.choose_pos kn
  have step : S*((k:ℝ)+1)=H*((p-m-k:ℕ):ℝ) := by
    dsimp [S,H];exact_mod_cast Nat.choose_succ_right_eq (p-m) k
  have dis := disjoint_count (p-2*m) m k
  have i : p-2*m+2*m=p := by dsimp [m];omega
  have j : p-2*m+m=p-m := by dsimp [m];omega
  rw [i,j] at dis
  have cov : B*N≤H*H := by dsimp [B,N,H];exact_mod_cast dis
  have mom := Green39VacancyMoments.second T (by simpa using fit) k
  rw [ZMod.card] at mom
  have summed := pairs hp T fit k
  have eqDec : ZMod.decidableEq p = (inferInstance : DecidableEq (ZMod p)) := Subsingleton.elim ..
  rw [eqDec] at summed
  have upper := mom.le.trans (Nat.mul_le_mul_left p summed)
  change (∑ A ∈ (univ : Finset (ZMod p)).powersetCard k, (A+T)ᶜ.card^2) ≤
    p*(p*(p-2*m).choose k+(p-m).choose k+2*(p-m).choose (k+1)) at upper
  unfold sliceMean mean holes
  rw [card_powersetCard, card_univ, ZMod.card]
  have total : (∑ A ∈ (univ : Finset (ZMod p)).powersetCard k, ((A+T)ᶜ.card:ℝ)^2) ≤
      (p:ℝ)*(p*B+H+2*S) := by dsimp [B,H,S];exact_mod_cast upper
  unfold meanCount scale
  change (∑ A ∈ (univ : Finset (ZMod p)).powersetCard k, ((A+T)ᶜ.card:ℝ)^2)/N ≤
    ((p:ℝ)*H/N)*(p*H/N+(1+2*((p-m-k:ℕ):ℝ)/((k:ℝ)+1)))
  refine (div_le_div_of_nonneg_right total np.le).trans ?_
  have kp : 0<(k:ℝ)+1 := by positivity
  have conv : (p:ℝ)*B ≤ p*H*H/N := by
    apply (le_div_iff₀ np).mpr
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left cov (Nat.cast_nonneg p)
  have fs : S=H*((p-m-k:ℕ):ℝ)/((k:ℝ)+1) := (eq_div_iff kp.ne').mpr step
  rw [fs]
  calc
    _ ≤ (p:ℝ)*(p*H*H/N+H+2*(H*((p-m-k:ℕ):ℝ)/((k:ℝ)+1)))/N := by gcongr
    _ = _ := by field_simp;ring

#print axioms exact_mean
#print axioms second_bound

end Green39PrimeVacancyVariance
