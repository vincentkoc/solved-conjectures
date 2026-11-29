import Erdos478CanonicalWeightedWindowImages
import Erdos478OddRationalCentres

/-! # A concrete dense family of factorial windows with joint image of asymptotically full size -/
namespace Erdos478.AnchorQuotients
open Finset Real Filter Topology
open scoped Classical
noncomputable section

private theorem floor_bounds {a b : ℝ} (ha : a<1) (hb : b≤1/2) {p : ℕ} (big : 5≤p) :
    powerWindow a p<p ∧ 2*powerWindow b p<p := by
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr (by omega)
  have one : (1:ℝ)<p := Nat.one_lt_cast.mpr (by omega)
  have x : (5:ℝ)≤p := by exact_mod_cast big
  have fa : (powerWindow a p:ℝ)≤(p:ℝ)^a := Nat.floor_le (rpow_nonneg pos.le _)
  have fb : (powerWindow b p:ℝ)≤(p:ℝ)^b := Nat.floor_le (rpow_nonneg pos.le _)
  have q := fa.trans_lt ((rpow_lt_rpow_of_exponent_lt one ha).trans_eq (rpow_one _))
  have root : (powerWindow b p:ℝ)≤sqrt p :=
    fb.trans ((rpow_le_rpow_of_exponent_le one.le hb).trans_eq (sqrt_eq_rpow _).symm)
  have two : (2:ℝ)<sqrt (p:ℝ) := (Real.lt_sqrt (by norm_num : (0:ℝ)≤2)).mpr (by linarith)
  have hh : 2*(powerWindow b p:ℝ)<p := by
    nlinarith only [root,Real.sq_sqrt pos.le,mul_pos (sqrt_pos.mpr pos) (sub_pos.mpr two)]
  exact ⟨by exact_mod_cast q,by exact_mod_cast hh⟩

/-- The centres are the explicit odd reduced fractions in the lower half of the prime interval.
The family size is quadratic in the allowed denominator. -/
theorem dense_joint_image [Fact p.Prime] {a b g : ℝ} (ha : a<1) (hb : b≤1/2)
    (big : 5≤p) (good : Regular a b g p) :
    let Q := powerWindow a p
    let h := powerWindow b p
    ∃ hn : 4*(Q/4)<p,let S := oddCentres hn
      (Q/4)^2≤36*S.card ∧ (∀ A∈S,A.q≤Q ∧ 2*A.s≤p) ∧
      ((indices S h).image (fun i => i.factorial%p))⊆(Ico 1 p).image (fun i => i.factorial%p) ∧
      (S.card:ℝ)*(h+1)-((indices S h).image (fun i => i.factorial%p)).card≤
        (S.card:ℝ)*(h+1)*missingEnvelope a b g p := by
  let Q := powerWindow a p
  let h := powerWindow b p
  obtain ⟨ql,hl⟩ := floor_bounds ha hb big
  have fit : 4*(Q/4)≤Q := by omega
  have hn := fit.trans_lt ql
  let S := oddCentres hn
  have range (A) (m : A∈S) : A.q≤Q ∧ 2*A.s≤p :=
    ⟨(oddCentres_range hn m).1.trans fit,(oddCentres_range hn m).2⟩
  have valid (A) (m : A∈S) : A.q≤Q ∧ A.s+h<p := by
    obtain ⟨q,s⟩ := range A m
    exact ⟨q,by change 2*h<p at hl;omega⟩
  exact ⟨hn,oddCentres_count hn,range,(canonical_weighted_family good Nat.prime_two (by decide) S (le_refl h) valid).2,
    relative_missing good Nat.prime_two (by decide) S valid⟩

/-- At span p^(1/4), the missing share is at most p^(-1/5)+p^(-1/20), simultaneously
for the dense explicit family and every subfamily. -/
theorem quarter_missing [Fact p.Prime] (good : Regular (1/40) (1/4) (1/20) p)
    (S : Finset (Anchor ℓ v p)) (prime : ℓ.Prime) (hv : 0<v)
    (valid : ∀ A∈S,A.q≤powerWindow (1/40) p ∧ A.s+powerWindow (1/4) p<p) :
    let h := powerWindow (1/4) p
    (S.card:ℝ)*(h+1)-((indices S h).image (fun i => i.factorial%p)).card≤
      (S.card:ℝ)*(h+1)*((p:ℝ)^(-(1/5:ℝ))+(p:ℝ)^(-(1/20:ℝ))) := by
  simpa only [missingEnvelope,show 2*(1/40:ℝ)-1/4= -(1/5:ℝ) by norm_num] using
    relative_missing good prime hv S valid

theorem quarter_count {X : ℕ} (hx : 2≤X) :
    (((Nat.primesLE X).filter (fun p => ¬Regular (1/40) (1/4) (1/20) p)).card:ℝ)≤
      (1+1440/19)*(X:ℝ)^(19/20:ℝ)+1 := by
  rw [exceptional_eq]
  convert sparse_count (a:=1/40) (b:=1/4) (g:=1/20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx using 1
  norm_num

#print axioms dense_joint_image
#print axioms quarter_missing
#print axioms quarter_count
end
end Erdos478.AnchorQuotients
