import Green39AdaptiveAffineHoles
import Green39BernoulliBlockWindow
import Green39TrimmedHoleComponents

/-! # Positive covering probability under bounded packing of the holes -/

open Finset Filter Real Green39TrimmedHoleComponents Green39BernoulliBlockWindow
open Green39CoveredBlockEntrance Green39IndependentSliceProbability
open scoped Topology Classical Pointwise

namespace Green39BoundedPackingPositive

theorem sample_loss {p k : ℕ} (large : 3 ≤ k) (high : p<(k+1)^2)
    (logs : 1 ≤ log (k:ℝ)) (short : 4*log (k:ℝ) ≤ k) :
    (p:ℝ)*inclusion k < k ∧
      (p:ℝ)*inclusion k*(1-inclusion k)/((k:ℝ)-p*inclusion k)^2 ≤ 4*(log (k:ℝ))^2/k := by
  let L := log (k:ℝ)
  let s := inclusion k
  have kp : 0<k := by omega
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have lp : 0<L := by dsimp [L]; linarith
  have denom : 0 < (k:ℝ)/(2*L) := by positivity
  have ds := density kp logs
  have pk : (p:ℝ) ≤ (k:ℝ)^2+2*k := by
    exact_mod_cast (show p≤k^2+2*k by nlinarith)
  have ks : (k:ℝ)*s=1-1/L := by dsimp [s,inclusion,L];field_simp
  have slack : (k:ℝ)/(2*L) ≤ (k:ℝ)-p*s := by
    have first := mul_le_mul_of_nonneg_right pk ds.1
    have split : ((k:ℝ)^2+2*k)*s=(k+2)*(1-1/L) := by rw [←ks];ring
    rw [split] at first
    apply (div_le_iff₀ (show 0<2*L by positivity)).mpr
    have u := mul_le_mul_of_nonneg_right first lp.le
    have id : (1/L)*L=1 := div_mul_cancel₀ _ lp.ne'
    dsimp only [L] at short ⊢
    dsimp only [L] at id u
    linarith only [u,short,id,congrArg ((k:ℝ)*·) id]
  have delta : 0<(k:ℝ)-p*s := denom.trans_le slack
  refine ⟨by change (p:ℝ)*s<k;linarith,?_⟩
  change (p:ℝ)*s*(1-s)/((k:ℝ)-p*s)^2 ≤ 4*L^2/k
  have num : (p:ℝ)*s*(1-s) ≤ k := by
    apply le_trans (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) ds.1) (by linarith only [ds.1] : 1-s≤1))
    linarith only [delta]
  calc
    _ ≤ (k:ℝ)/((k:ℝ)/(2*L))^2 := div_le_div₀ kr.le num (sq_pos_of_pos denom)
      (pow_le_pow_left₀ denom.le slack _)
    _ = _ := by field_simp;ring

theorem finite {p k m H : ℕ} [NeZero p] (large : 3 ≤ k) (low : k^2≤p) (high : p<(k+1)^2)
    (fit : m≤p) (T : Finset (ZMod p)) {C : ℝ} (cn : 0 ≤ C)
    (center : log (k:ℝ)-C ≤ (m:ℝ)/k)
    (logs : 1≤ log (k:ℝ)) (short : 4*log (k:ℝ) ≤ k) (rare : envelope C H/k ≤ 1/2)
    (packing : ∀ (Q : Finset ℕ), Q ⊆ (range m).filter (fun j : ℕ => (j:ZMod p)∉T) →
      separated k Q → Q.card ≤ H) :
    exp (-(4*envelope C H)) - 4*(log (k:ℝ))^2/k ≤
      chance (fun A : Finset (ZMod p) => A+T=univ) k := by
  obtain ⟨U,sub,len,edges⟩ := trim_of_packing T fit (by omega : 0<k) packing
  have kp : 0<k := by omega
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  let s := inclusion k
  let q := 1-s
  let z := q^U.card*(1+(k:ℝ)*s*(exits U).card)
  have length : log (k:ℝ)-C-2*H ≤ (U.card:ℝ)/k := by
    have len' : (m:ℝ) ≤ U.card+2*(k:ℝ)*H := by exact_mod_cast len
    apply (le_div_iff₀ kr).mpr
    linarith only [len',(le_div_iff₀ kr).mp center]
  have miss := unavailable kp logs cn length
  have ds := density kp logs
  have width : 1+(k:ℝ)*s*(exits U).card ≤ (H:ℝ)+2 := by
    have u := mul_le_mul_of_nonneg_right ds.2.2 (Nat.cast_nonneg (exits U).card (α:=ℝ))
    have e : ((exits U).card:ℝ) ≤ (H:ℝ)+1 := by exact_mod_cast edges
    change 1+(k:ℝ)*inclusion k*(exits U).card ≤ _
    linarith only [u,e]
  have qn : 0≤q := sub_nonneg.mpr ds.2.1
  have upper : z ≤ envelope C H/k := by
    calc
      z ≤ (exp (C+2*H+1)/k)*((H:ℝ)+2) := mul_le_mul miss width
        (by dsimp [s]; positivity [ds.1]) (by positivity)
      _ = _ := by unfold envelope;ring
  have hp : p/k+1 ≤ 2*k := by
    have zt : p/k<k+3 := (Nat.div_lt_iff_lt_mul kp).mpr (by nlinarith)
    omega
  have block := accumulation kp (by unfold envelope; positivity) rare upper hp
  have loss := sample_loss large high logs short
  have fixed := Green39BlockCoverTransfer.lower (by nlinarith : k≤p) kp U T sub
    (s:=s) (q:=q) (by dsimp [q];ring) ds.1 qn loss.1 (by
      change 0 ≤ 1-z
      linarith only [rare,upper])
  linarith only [block,loss.2,fixed]


theorem bounded_below (p m : ℕ → ℕ) [∀ u,NeZero (p u)] (T : ∀ u,Finset (ZMod (p u)))
    (grow : Tendsto p atTop atTop) {C : ℝ} (cn : 0 ≤ C) (H : ℕ)
    (fit : ∀ᶠ u in atTop, m u ≤ p u)
    (center : ∀ᶠ u in atTop, log ((p u).sqrt:ℝ)-C ≤ (m u:ℝ)/(p u).sqrt)
    (packing : ∀ᶠ u in atTop, ∀ (Q : Finset ℕ),
      Q ⊆ (range (m u)).filter (fun j : ℕ => (j:ZMod (p u))∉T u) →
      separated (p u).sqrt Q → Q.card ≤ H) :
    ∀ᶠ u in atTop, exp (-(4*envelope C H))/2 ≤
      chance (fun A : Finset (ZMod (p u)) => A+T u=univ) (p u).sqrt := by
  let k := fun u => (p u).sqrt
  have kg : Tendsto k atTop atTop := Green39AdaptiveAffineHoles.sqrt_top.comp grow
  have kr : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp kg
  have logtop := Green39CouponWindowScale.log_top.comp kg
  have ratio := (Green39CouponWindowScale.log_loss 1).comp kg
  have tail := ((Green39CouponWindowScale.log_loss 2).comp kg).const_mul (4:ℝ)
  rw [mul_zero] at tail
  have env := (tendsto_const_nhds (x:=envelope C H)).div_atTop kr
  have half : 0 < exp (-(4*envelope C H))/2 := by positivity
  filter_upwards [kg.eventually_ge_atTop 3,logtop.eventually_ge_atTop 1,fit,center,packing,
    ratio.eventually_le_const (show (0:ℝ)<1/4 by norm_num),
    env.eventually_le_const (show (0:ℝ)<1/2 by norm_num),tail.eventually_le_const half] with
    u large logs mf cc pack small rare err
  have kp : 0 < (k u:ℝ) := by exact_mod_cast (show 0 < k u by omega)
  change log (k u:ℝ)^1/k u ≤ 1/4 at small
  rw [pow_one] at small
  have short := (div_le_iff₀ kp).mp small
  have lb := finite large (Nat.sqrt_le' _) (Nat.lt_succ_sqrt' _) mf (T u) cn cc logs
    (by linarith only [short]) rare pack
  change 4*((log (k u:ℝ))^2/k u) ≤ _ at err
  change _ ≤ chance _ (k u)
  rw [←mul_div_assoc] at err
  linarith only [err,lb]

#print axioms bounded_below

#print axioms sample_loss
#print axioms finite

end Green39BoundedPackingPositive
