import ThetaRationalRowApproximation
import ThetaRowLabelPacking

/-! Change from the actual rational slope to a common model for both sides of a cusp. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaPairedHardyApproximation
open ThetaRationalRowLabels ThetaRowLabelPacking ThetaRationalRows
open ThetaDiagonal (U rep)

def oriented (p b j n : ℕ) : ℝ :=
  if j%2=1 then -(S' (index p b j n) p : ℝ) else (S' (index p b j n) p : ℝ)

def model (p b n : ℕ) : ℝ := p/(2*(n : ℝ)*b^2)

theorem oriented_error {p b j n : ℕ} [Fact p.Prime] (hp : p%2=1) (hb : b%2=1)
    (hj : j<b) (hc : j.Coprime b) (hbp : b<p) (hu : 16*(num p b j n*b)^2 ≤ p) :
    |oriented p b j n-(p : ℝ)/(num p b j n*b : ℕ)| ≤ (num p b j n*b : ℕ)+1 := by
  let u := num p b j n
  let x := raw p b j n
  have hb0 : 0<b := by omega
  obtain ⟨hxu,hu0,_⟩ := coordinates (p:=p) (j:=j) (n:=n) hb0
  change b*x = j*p+u at hxu
  have hq : u*b ≤ p := by change 16*(u*b)^2 ≤ p at hu; nlinarith [Nat.le_mul_self (u*b)]
  have hup : u<p := by
    have h := Nat.le_mul_of_pos_right u hb0
    change 16*(u*b)^2 ≤ p at hu
    nlinarith [Nat.le_mul_self (u*b),show 0<u*b from Nat.mul_pos hu0 hb0]
  have hxp : x<p := by
    by_contra! he
    have h₁ := Nat.mul_le_mul_left b he
    have h₂ := Nat.mul_le_mul_right p (show j+1 ≤ b from hj)
    nlinarith only [hxu,hup,h₁,h₂]
  have hx0 : 0<x := by dsimp [x,raw]; positivity
  have hp' := (Fact.out : p.Prime)
  let A := ZMod.unitOfCoprime u (small_coprime hp' hu0 hup)
  let B := ZMod.unitOfCoprime b (small_coprime hp' hb0 hbp)
  let X := ZMod.unitOfCoprime x (small_coprime hp' hx0 hxp)
  have he : A/B=X := by
    apply (div_eq_iff_eq_mul).mpr
    apply Units.ext
    change (u : ZMod p) = (x : ZMod p)*b
    have hz := congrArg (fun k : ℕ => (k : ZMod p)) hxu
    simpa [Nat.cast_mul,Nat.cast_add,mul_comm] using hz.symm
  have hrow := ThetaRationalRowApproximation.row_error (odd_num hp hb) hb
    (coprime_num hb0 hc (small_coprime hp' hb0 hbp).symm) hp A B
    (ZMod.coe_unitOfCoprime _ _) (ZMod.coe_unitOfCoprime _ _)
  rw [he] at hrow
  have hx : rep X = x := ZMod.val_natCast_of_lt hxp
  have hneg : rep (-X) = p-x := by
    change (-(X : ZMod p)).val = _
    let : NeZero (X : ZMod p) := ⟨X.ne_zero⟩
    rw [ZMod.val_neg_of_ne_zero (X : ZMod p)]
    exact congrArg (p-·) hx
  have hpar : x%2 = side j := by dsimp [x,raw,side]; omega
  unfold oriented
  by_cases h : j%2=1
  · have hodd : rep (-X)%2=1 := by rw [hneg]; unfold side at hpar; omega
    have ht := row_eq_S' (a := -X) hp (mem_filter.mpr ⟨mem_univ _,hodd⟩)
    rw [hneg,Nat.sub_sub_self hxp.le,row_neg hp] at ht
    change -row X = S' (raw p b j n) p at ht
    simp only [index,if_pos h]
    rw [← ht,Int.cast_neg,neg_neg]
    exact hrow
  · have hodd : rep X%2=1 := by rw [hx]; unfold side at hpar; omega
    have ht := row_eq_S' (a := X) hp (mem_filter.mpr ⟨mem_univ _,hodd⟩)
    rw [hx] at ht
    change row X = S' (p-raw p b j n) p at ht
    simp only [index,if_neg h]
    rw [← ht]
    exact hrow


private theorem shift {p b j n : ℕ} (hb : 0<b) (hn : 0<n) :
    |(p : ℝ)/(num p b j n*b : ℕ)-model p b n| ≤ p/((n : ℝ)^2*b^2) := by
  let u := num p b j n
  have hl : 2*n*b ≤ u := by
    have hh := Nat.mod_lt (j*p) (by omega : 0<2*b)
    have hpos : 2*n*b+2*b ≤ (2*(n+1)+side j)*b := by
      nlinarith only [Nat.zero_le (side j*b)]
    dsimp [u,num]
    omega
  have h₁ : 2*(n : ℝ)*b ≤ u := by exact_mod_cast hl
  have h₂ : (u : ℝ) ≤ (2*(n : ℝ)+3)*b := by exact_mod_cast (coordinates (p:=p) (j:=j) (n:=n) hb).2.2
  have hb' : (0 : ℝ)<b := Nat.cast_pos.mpr hb
  have hn' : (0 : ℝ)<n := Nat.cast_pos.mpr hn
  have hu : (0 : ℝ)<u := Nat.cast_pos.mpr (coordinates (p:=p) (j:=j) (n:=n) hb).2.1
  have hz : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  change |(p : ℝ)/(u*b : ℕ)-_| ≤ _
  rw [Nat.cast_mul]
  unfold model
  have hden : 2*(n : ℝ)*b^2 ≤ u*b := by nlinarith only [mul_le_mul_of_nonneg_right h₁ hb'.le]
  rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_left hz (by positivity) hden))]
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hz hn'.le) (sub_nonneg.mpr h₂),
    mul_nonneg hz (sub_nonneg.mpr h₁),mul_nonneg (mul_nonneg hz hn'.le) hb'.le]

theorem common_model {p K b j n s : ℕ} [Fact p.Prime] (hp : p%2=1)
    (hK : 16*(cap K)^2 ≤ p) (hk : (⟨b,(j,n)⟩ : Key) ∈ keys K s) (hn : 0<n) :
    |oriented p b j n-model p b n| ≤ (cap K : ℝ)+1+p/((n : ℝ)^2*b^2) := by
  obtain ⟨h₃,hbK,hb,hj,hc,_,hnK⟩ := spec.mp hk
  have hb0 : 0<b := by omega
  have hq := cross (p:=p) (j:=j) hb0 hbK hbK hnK.le
  have hh := oriented_error hp hb hj hc (denom_lt hb0 hbK hK)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 2)).trans hK)
  exact (abs_sub_le _ ((p : ℝ)/(num p b j n*b : ℕ)) _).trans
    (add_le_add (hh.trans (by exact_mod_cast Nat.succ_le_succ hq)) (shift hb0 hn))

#print axioms oriented_error
#print axioms common_model
end Arxiv.«2501.03234».ThetaPairedHardyApproximation
