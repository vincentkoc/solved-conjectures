import ThetaRationalRowGrid

/-! Odd rational slopes giving prescribed signs of original Hardy rows at any large prime. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaRationalRowLabels
open ThetaDiagonal (U rep oddReps)
open ThetaRationalRows

def side (j : ℕ) := 1-j%2
def raw (p b j n : ℕ) := 2*(n+1+j*p/(2*b))+side j
def num (p b j n : ℕ) := (2*(n+1)+side j)*b-(j*p%(2*b))
def index (p b j n : ℕ) := if j%2=1 then raw p b j n else p-raw p b j n

theorem coordinates {p b j n : ℕ} (hb : 0<b) :
    b*raw p b j n = j*p+num p b j n ∧ 0<num p b j n ∧
    num p b j n ≤ (2*n+3)*b := by
  have hr := Nat.mod_lt (j*p) (by omega : 0<2*b)
  have hd := Nat.mod_add_div (j*p) (2*b)
  have h₁ : 2*b ≤ (2*(n+1)+side j)*b := by
    apply Nat.mul_le_mul_right; omega
  have h₂ : side j ≤ 1 := by unfold side; omega
  have hu := Nat.sub_add_cancel (show j*p%(2*b) ≤ (2*(n+1)+side j)*b by omega)
  constructor
  · unfold raw num
    nlinarith only [hd,hu]
  · unfold num
    exact ⟨by omega,(Nat.sub_le _ _).trans (Nat.mul_le_mul_right b (by omega))⟩

lemma odd_num {p b j n : ℕ} (hp : p%2=1) (hb : b%2=1) : num p b j n%2=1 := by
  have h := congrArg (·%2) (coordinates (p:=p) (b:=b) (j:=j) (n:=n) (by omega)).1
  simp only [Nat.mul_mod,Nat.add_mod,hp,hb,one_mul,mul_one,raw,Nat.mod_self,zero_mul,
    Nat.mod_mod] at h
  unfold side at h
  omega

lemma coprime_num {p b j n : ℕ} (hb : 0<b) (hc : j.Coprime b) (hp : p.Coprime b) :
    (num p b j n).Coprime b := by
  let u := num p b j n
  have h := (coordinates (p:=p) (b:=b) (j:=j) (n:=n) hb).1
  have h₁ := Nat.gcd_dvd_left u b
  have h₂ := Nat.gcd_dvd_right u b
  have h₃ : u.gcd b ∣ j*p+u := h ▸ dvd_trans h₂ (dvd_mul_right b _)
  exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_mul_iff_left.mpr ⟨hc,hp⟩) ((Nat.dvd_add_iff_left h₁).mpr h₃) h₂

lemma small_coprime {p x : ℕ} (hp : p.Prime) (hx : 0<x) (hl : x<p) : x.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (fun h => Nat.not_le_of_lt hl (Nat.le_of_dvd hx h))).symm

theorem actual {p b j n : ℕ} [Fact p.Prime] (hp : p%2=1) (hb : b%2=1)
    (hj : j<b) (hc : j.Coprime b) (hbp : b<p) (hu : 16*(num p b j n*b)^2 ≤ p) :
    let h := index p b j n
    0<h ∧ h<p ∧ Even h ∧
    (p : ℤ) ≤ 2*(num p b j n*b : ℕ)*(if j%2=1 then -S' h p else S' h p) := by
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
  have hrow := ThetaRationalRowGrid.large (odd_num hp hb) hb
    (coprime_num hb0 hc (small_coprime hp' hb0 hbp).symm) hp hu A B
    (ZMod.coe_unitOfCoprime _ _) (ZMod.coe_unitOfCoprime _ _)
  rw [he] at hrow
  have hx : rep X = x := ZMod.val_natCast_of_lt hxp
  have hneg : rep (-X) = p-x := by
    change (-(X : ZMod p)).val = _
    let : NeZero (X : ZMod p) := ⟨X.ne_zero⟩
    rw [ZMod.val_neg_of_ne_zero (X : ZMod p)]
    exact congrArg (p-·) hx
  have hpar : x%2 = side j := by dsimp [x,raw,side]; omega
  change 0 < index p b j n ∧ index p b j n<p ∧ Even (index p b j n) ∧ _
  by_cases h : j%2=1
  · have hodd : rep (-X)%2=1 := by rw [hneg]; unfold side at hpar; omega
    have ht := row_eq_S' (a := -X) hp (mem_filter.mpr ⟨mem_univ _,hodd⟩)
    rw [hneg,Nat.sub_sub_self hxp.le,row_neg hp] at ht
    change -row X = S' (raw p b j n) p at ht
    simp only [index,if_pos h]
    exact ⟨hx0,hxp,Nat.even_iff.mpr (by unfold side at hpar; omega),by simpa only [← ht,neg_neg] using hrow⟩
  · have hodd : rep X%2=1 := by rw [hx]; unfold side at hpar; omega
    have ht := row_eq_S' (a := X) hp (mem_filter.mpr ⟨mem_univ _,hodd⟩)
    rw [hx] at ht
    change row X = S' (p-raw p b j n) p at ht
    simp only [index,if_neg h]
    exact ⟨by omega,by omega,Nat.even_iff.mpr (by omega),by simpa only [← ht] using hrow⟩

#print axioms coordinates
#print axioms actual
end Arxiv.«2501.03234».ThetaRationalRowLabels
