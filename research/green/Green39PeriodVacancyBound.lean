import Green39RemoteDifferenceBound
import Green39PrimeCoverChance

/-! # The number of almost-preserving shifts required by a fixed cover probability -/

open Finset Real Green39SplitAvoidance Green39TemplateLossProfile Green39RemoteDifferenceBound
open Green39PrimeVacancyVariance Green39PrimeCoverChance Green39VacancyMoments
open Green39IndependentSliceProbability Green39FixedTemplateMeans Green39BurntgogiSlice
open Green39SharpAffineHoles Green39PairedAvoidanceCounts
open scoped Pointwise Classical

namespace Green39PeriodVacancyBound

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

private theorem normalized {p : ℕ} [NeZero p] (T : Finset (ZMod p)) (fit : 2*T.card≤p)
    (k : ℕ) (kn : k≤p-T.card) :
    sliceMean univ k (fun A => (holes T A)^2) = meanCount p T.card k *
      ∑ d : ZMod p, avoid (p-T.card) k (defect T d) := by
  let n := p-T.card
  have den : 0<(n.choose k:ℝ) := by dsimp [n];exact_mod_cast Nat.choose_pos kn
  have eqDec : ZMod.decidableEq p = (inferInstance : DecidableEq (ZMod p)) := Subsingleton.elim ..
  have eq (d : ZMod p) : n-defect T d=p-2*T.card+T.addConvolution (-T) d := by
    unfold defect;rw [eqDec]
    have h : T.addConvolution (-T) d ≤ T.card := addConvolution_le_card_left
    dsimp [n];omega
  have mom := second T (by simpa using fit) k
  rw [ZMod.card] at mom
  unfold sliceMean mean holes meanCount avoid
  rw [card_powersetCard,card_univ,ZMod.card,←sum_div]
  simp only [←Nat.cast_pow,←Nat.cast_sum, mom, Nat.cast_mul]
  change (p:ℝ)*↑(∑ d : ZMod p, (p-2*T.card+T.addConvolution (-T) d).choose k) /p.choose k =
    ((p:ℝ)*n.choose k/p.choose k) * (↑(∑ d : ZMod p, (n-defect T d).choose k)/n.choose k)
  simp_rw [eq]
  field_simp

private theorem baseline {p m k : ℕ} (fit : 2*m≤p) (kn : k≤p-m) :
    (p:ℝ)*avoid (p-m) k m ≤ meanCount p m k := by
  have dn : 0<((p-m).choose k:ℝ) := by exact_mod_cast Nat.choose_pos kn
  have dp : 0<(p.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (show k≤p by omega)
  have u := disjoint_count (p-2*m) m k
  rw [show p-2*m+2*m=p by omega,show p-2*m+m=p-m by omega] at u
  unfold avoid meanCount
  rw [show p-m-m=p-2*m by omega,←mul_div_assoc,div_le_div_iff₀ dn dp]
  have v : ((p-2*m).choose k:ℝ)*p.choose k ≤ ((p-m).choose k:ℝ)*(p-m).choose k := by exact_mod_cast u
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left v (Nat.cast_nonneg p)

theorem necessary {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (fit : 2*T.card≤p)
    (k j L : ℕ) (jk : j≤k) (kn : k≤p-T.card) (part : j<p-T.card) (room : T.card≤p-T.card-j) :
    let P := chance (fun A => A+T=univ) k
    P*meanCount p T.card k ≤ (1-P)*((near T L).card+remainder (p-T.card) k j L) := by
  let n := p-T.card
  let P := chance (fun A => A+T=univ) k
  let Q := chance (fun A => A+T≠univ) k
  let M := meanCount p T.card k
  let C := ((near T L).card:ℝ)+remainder n k j L
  have legal : k≤Fintype.card (ZMod p) := by rw [ZMod.card];omega
  have qp : 0≤Q := by dsimp [Q,chance];positivity
  have norm : P+Q=1 := complement_chance legal _
  have h := sum_bound hp T fit n k j L jk kn part room
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  have bas := baseline fit kn
  have upper : (∑ d : ZMod p, avoid n k (defect T d)) ≤ M+C := by
    change (∑ d : ZMod p, avoid n k (defect T d))-(p:ℝ)*avoid n k T.card≤C at h
    change (p:ℝ)*avoid n k T.card≤M at bas
    linarith only [h,bas]
  have mp : 0<M := by
    dsimp [M,meanCount]
    exact div_pos (mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.choose_pos kn))
      (by exact_mod_cast Nat.choose_pos (show k≤p by omega))
  have second := second_moment T k
  rw [exact_mean, normalized T fit k kn] at second
  have hq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper mp.le) qp
  change M^2 ≤ Q*(M*∑ d : ZMod p, avoid n k (defect T d)) at second
  have bound := second.trans hq
  have one : M ≤ Q*(M+C) := (mul_le_mul_iff_right₀ mp).mp (by nlinarith only [bound])
  change P*M ≤ (1-P)*C
  rw [show P=1-Q by linarith only [norm]];nlinarith only [one]

#print axioms necessary

end Green39PeriodVacancyBound
