import Green39PrimeGapIntensity
import Green39AdaptiveProgressionFraction
import Green39SliceTailTransfer

/-! # Finite exact-slice bounds from two nearby independent sampling densities -/

open Real Finset Green39DirectionScale Green39GapWindowScale Green39AdaptiveProgressionFraction
open Green39SliceTailTransfer Green39DirectionVacancyMoments Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39ExactDirectionTail

variable {p k : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem basics (root : p.sqrt=k) (large : 2≤cutoff k) (z : ℝ) (lo : -1≤z) (hi : z≤1) :
    let s := density z k
    0<s ∧ s≤1 ∧ (k:ℝ)/2≤p*s ∧ s*k≤2 ∧ (p:ℝ)*s≤4*k := by
  let J : ℝ := cutoff k
  have jp : (2:ℝ)≤J := by dsimp only [J];exact_mod_cast large
  have pos : 0<J := by linarith only [jp]
  have size : (cutoff k)^8≤k := (bounds k).1
  have k2 : 2≤k := large.trans ((Nat.le_self_pow (by decide : 8≠0) (cutoff k)).trans size)
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have kr : (2:ℝ)≤k := by exact_mod_cast k2
  have low : (1:ℝ)/2≤1+z/J := by
    have t := (le_div_iff₀ pos).mpr (show (-1/2:ℝ)*J≤z by linarith only [jp,lo])
    linarith only [t]
  have high : 1+z/J≤2 := by
    have t := (div_le_iff₀ pos).mpr (show z≤1*J by linarith only [jp,hi])
    linarith only [t]
  have sq : (k:ℝ)^2≤p := by exact_mod_cast (root ▸ Nat.sqrt_le' p)
  have range : (p:ℝ)≤(k:ℝ)^2+2*k := by exact_mod_cast (show p≤k^2+2*k by
    have h : p<(k+1)^2 := root ▸ Nat.lt_succ_sqrt' p
    nlinarith only [h])
  let a := 1+z/J
  have ap : 0<a := by dsimp [a];linarith only [low]
  change 0<a/k ∧ a/k≤1 ∧ (k:ℝ)/2≤p*(a/k) ∧ a/k*k≤2 ∧ (p:ℝ)*(a/k)≤4*k
  refine ⟨div_pos ap kp,(div_le_one kp).mpr (high.trans kr),?_,by simpa [kp.ne'] using high,?_⟩
  · calc
      _ ≤ k*a := by dsimp [a];nlinarith only [mul_le_mul_of_nonneg_left low kp.le]
      _ = (k:ℝ)^2*(a/k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right sq (div_nonneg ap.le kp.le)
  · have h := mul_le_mul_of_nonneg_right range (div_nonneg ap.le kp.le)
    refine h.trans ?_
    rw [←mul_div_assoc];apply (div_le_iff₀ kp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left high (show 0≤(k:ℝ)^2+2*k by positivity),
      mul_le_mul_of_nonneg_left kr kp.le]

omit [Fact p.Prime] in
private theorem offset (root : p.sqrt=k) (large : 2≤cutoff k) :
    let J : ℝ := cutoff k
    (k:ℝ)/(2*J) ≤ k-p*density (-1) k ∧ (k:ℝ)/(2*J) ≤ p*density 1 k-k := by
  intro J
  have jp : (2:ℝ)≤J := by dsimp only [J];exact_mod_cast large
  have pos : 0<J := by linarith only [jp]
  have sq : (k:ℝ)^2≤p := by exact_mod_cast (root ▸ Nat.sqrt_le' p)
  have hi : (p:ℝ)≤(k:ℝ)^2+2*k := by exact_mod_cast (show p≤k^2+2*k by
    have h : p<(k+1)^2 := root ▸ Nat.lt_succ_sqrt' p
    nlinarith only [h])
  have big : J^8≤k := by dsimp only [J];exact_mod_cast (bounds k).1
  have four : 4*J≤(k:ℝ) := by
    have j3 : 4≤J^2 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) jp 2]
    have h := pow_le_pow_right₀ (by linarith only [jp] : 1≤J) (by decide : 3≤8)
    nlinarith only [mul_le_mul_of_nonneg_right j3 pos.le,h,big]
  have kp : 0<(k:ℝ) := by linarith only [four,pos]
  constructor
  · have h := mul_le_mul_of_nonneg_right hi (basics root large (-1) (by norm_num) (by norm_num)).1.le
    apply (le_sub_iff_add_le).mpr
    refine (add_le_add le_rfl h).trans ?_
    change (k:ℝ)/(2*J)+((k:ℝ)^2+2*k)*((1+(-1)/J)/k)≤k
    field_simp
    nlinarith only [four,mul_le_mul_of_nonneg_right four kp.le,kp.le]
  · have h := mul_le_mul_of_nonneg_right sq (basics root large 1 (by norm_num) (by norm_num)).1.le
    apply (le_sub_iff_add_le).mpr
    refine le_trans ?_ h
    change (k:ℝ)/(2*J)+k ≤ (k:ℝ)^2*((1+1/J)/k)
    field_simp; nlinarith only [kp.le,pos.le,mul_nonneg kp.le pos.le]

omit [Fact p.Prime] in
private theorem tail_size {d a : ℝ} (large : 2≤cutoff k) (small : a≤4*k)
    (offset : (k:ℝ)/(2*cutoff k)≤d) : a/d^2 ≤ 16/(cutoff k:ℝ)^6 := by
  let J : ℝ := cutoff k
  have jp : 0<J := by dsimp [J];exact_mod_cast (show 0<cutoff k by omega)
  have size : J^8≤k := by dsimp [J];exact_mod_cast (bounds k).1
  have kp : 0<(k:ℝ) := (pow_pos jp _).trans_le size
  have half : 0<(k:ℝ)/(2*J) := by positivity
  have lower := pow_le_pow_left₀ half.le offset 2
  have dp : 0<d := half.trans_le offset
  calc
    _ ≤ (4*k)/((k:ℝ)/(2*J))^2 := div_le_div₀ (by positivity) small (sq_pos_of_pos half) lower
    _ = 16*J^2/k := by field_simp;ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ kp (pow_pos jp 6)).mpr
      change 16*J^2*J^6 ≤ 16*k
      nlinarith only [size]

theorem below {m : ℕ} (root : p.sqrt=k) (large : 2≤cutoff k) (room : m<p)
    (budget : m≤cutoff k*k) (x : ℝ) :
    let J : ℝ := cutoff k
    let s := density (-1) k
    let t := 1-s
    let g := law p m s t
    x<g → p*(s*t^m)≤J →
      1-chance (fun A : Finset (ZMod p) => x≤covers m A) k ≤
        166/(J^2*(g-x)^2)+16/J^6 := by
  intro J s t g gx rj
  obtain ⟨sp,s1,low,high,upper⟩ := basics root large (-1) (by norm_num) (by norm_num)
  have tp : 0 ≤ t := sub_nonneg.mpr s1
  have t1 : t≤1 := sub_le_self _ sp.le
  have norm : s+t=1 := by dsimp [t];ring
  have kp : 0<k := (Nat.pow_pos (by omega : 0<cutoff k)).trans_le (bounds k).1
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have jp : 0<J := by dsimp [J];exact_mod_cast (show 0<cutoff k by omega)
  have diff := (offset root large).1
  have dpos := (div_pos kr (mul_pos (by norm_num : (0:ℝ)<2) jp)).trans_le diff
  have fit : k≤Fintype.card (ZMod p) := by rw [ZMod.card,←root];exact Nat.sqrt_le_self _
  have mean := Green39AdaptiveProgressionFraction.mean_square large (bounds k).1 (root ▸ Nat.sqrt_le' p)
    room budget norm sp tp low high rj
  have h := Green39SliceTailTransfer.below (covers (p:=p) m) (fun _ _ ab => mono m ab)
    fit sp.le tp norm gx (by rw [ZMod.card];exact sub_pos.mp dpos)
  dsimp only at h
  rw [ZMod.card] at h
  refine h.trans (add_le_add ?_ ?_)
  · refine (div_le_div_of_nonneg_right mean (sq_nonneg _)).trans_eq ?_
    rw [div_div]
  · apply tail_size large _ diff
    exact (mul_le_mul_of_nonneg_left t1 (mul_nonneg (Nat.cast_nonneg p) sp.le)).trans
      (by simpa only [mul_one] using upper)

theorem above {m : ℕ} (root : p.sqrt=k) (large : 2≤cutoff k) (room : m<p)
    (budget : m≤cutoff k*k) (x : ℝ) :
    let J : ℝ := cutoff k
    let s := density 1 k
    let t := 1-s
    let g := law p m s t
    g<x → p*(s*t^m)≤J →
      chance (fun A : Finset (ZMod p) => x≤covers m A) k ≤
        166/(J^2*(x-g)^2)+16/J^6 := by
  intro J s t g gx rj
  obtain ⟨sp,s1,low,high,upper⟩ := basics root large 1 (by norm_num) (by norm_num)
  have tp : 0 ≤ t := sub_nonneg.mpr s1
  have t1 : t≤1 := sub_le_self _ sp.le
  have norm : s+t=1 := by dsimp [t];ring
  have kp : 0<k := (Nat.pow_pos (by omega : 0<cutoff k)).trans_le (bounds k).1
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have jp : 0<J := by dsimp [J];exact_mod_cast (show 0<cutoff k by omega)
  have diff := (offset root large).2
  have dpos := (div_pos kr (mul_pos (by norm_num : (0:ℝ)<2) jp)).trans_le diff
  have fit : k≤Fintype.card (ZMod p) := by rw [ZMod.card,←root];exact Nat.sqrt_le_self _
  have mean := Green39AdaptiveProgressionFraction.mean_square large (bounds k).1 (root ▸ Nat.sqrt_le' p)
    room budget norm sp tp low high rj
  have h := Green39SliceTailTransfer.above (covers (p:=p) m) (fun _ _ ab => mono m ab)
    fit sp.le tp norm gx (by rw [ZMod.card];exact sub_pos.mp dpos)
  dsimp only at h
  rw [ZMod.card] at h
  refine h.trans (add_le_add ?_ ?_)
  · refine (div_le_div_of_nonneg_right mean (sq_nonneg _)).trans_eq ?_
    rw [div_div]
  · apply tail_size large _ diff
    exact (mul_le_mul_of_nonneg_left t1 (mul_nonneg (Nat.cast_nonneg p) sp.le)).trans
      (by simpa only [mul_one] using upper)

/-- A single comparison for a monotone event, including unions over all directions. -/
theorem upper_sample (root : p.sqrt=k) (large : 2≤cutoff k)
    (P : Finset (ZMod p) → Prop) (up : ∀ A B,A⊆B → P A → P B) :
    let s := density 1 k
    let t := 1-s
    0 ≤ s ∧ 0 ≤ t ∧ chance P k ≤ Green39WeightedSubsetAverage.avg s t univ
      (fun A => Green39IndependentHitting.mark (P A))+16/(cutoff k:ℝ)^6 := by
  intro s t
  obtain ⟨sp,s1,_,_,upper⟩ := basics root large 1 (by norm_num) (by norm_num)
  have tp : 0 ≤ t := sub_nonneg.mpr s1
  have t1 : t≤1 := sub_le_self _ sp.le
  have norm : s+t=1 := by dsimp [t];ring
  have kp : 0<k := (Nat.pow_pos (by omega : 0<cutoff k)).trans_le (bounds k).1
  have jp : 0<(cutoff k:ℝ) := by exact_mod_cast (show 0<cutoff k by omega)
  let d : ℝ := p*s-k
  have diff := (offset root large).2
  have pos : 0<d := (div_pos (by exact_mod_cast kp : (0:ℝ)<k) (by positivity : 0<2*(cutoff k:ℝ))).trans_le diff
  have fit : k≤Fintype.card (ZMod p) := by rw [ZMod.card,←root];exact Nat.sqrt_le_self _
  have h := (Green39ProgressionSliceSandwich.sandwich P up fit norm sp.le tp).2
  have tail := Green39SampleSizeDeviation.squared_tail norm sp.le tp (univ : Finset (ZMod p))
    (fun A => A.card<k) d (by
      intro A _ small
      simp only [card_univ,ZMod.card]
      have card : (A.card:ℝ)<k := by exact_mod_cast small
      have cmp : d≤p*s-A.card := by dsimp [d];linarith
      have sq := pow_le_pow_left₀ pos.le cmp 2
      nlinarith only [sq])
  simp only [card_univ,ZMod.card] at tail
  refine ⟨sp.le,tp,h.trans (add_le_add le_rfl ?_)⟩
  have estimate : Green39WeightedSubsetAverage.avg s t univ (fun A : Finset (ZMod p) =>
      Green39IndependentHitting.mark (A.card<k))≤p*s*t/d^2 :=
    (le_div_iff₀ (sq_pos_of_pos pos)).mpr (by simpa only [mul_comm _ (d^2)] using tail)
  apply estimate.trans
  apply tail_size large _ diff
  exact (mul_le_mul_of_nonneg_left t1 (mul_nonneg (Nat.cast_nonneg p) sp.le)).trans
    (by simpa only [mul_one] using upper)

#print axioms upper_sample
#print axioms below
#print axioms above

end Green39ExactDirectionTail
