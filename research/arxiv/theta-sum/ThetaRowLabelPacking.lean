import ThetaRationalRowLabels

/-! Distinct original even numerators for each parity-selected rational label. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaRowLabelPacking
open ThetaRationalRowLabels

abbrev Key := Σ _ : ℕ, ℕ × ℕ

def denoms (K : ℕ) := (Icc 3 K).filter fun b => b%2=1
def residues (b s : ℕ) := (range b).filter fun j => j.Coprime b ∧ j%2=s
def keys (K s : ℕ) : Finset Key := (denoms K).sigma fun b => residues b s ×ˢ range K
def cap (K : ℕ) := (2*K+3)*K^2
def number (p : ℕ) (z : Key) := index p z.1 z.2.1 z.2.2

theorem spec {K s b j n : ℕ} : (⟨b,(j,n)⟩ : Key) ∈ keys K s ↔
    3 ≤ b ∧ b ≤ K ∧ b%2=1 ∧ j<b ∧ j.Coprime b ∧ j%2=s ∧ n<K := by
  simp [keys,residues,denoms,and_assoc]

theorem cross {p K b b' j n : ℕ} (hb : 0<b) (hbK : b ≤ K) (hb' : b' ≤ K) (hn : n ≤ K) :
    num p b j n*b' ≤ cap K := by
  have h := (coordinates (p:=p) (j:=j) (n:=n) hb).2.2
  calc
    _ ≤ ((2*n+3)*b)*b' := Nat.mul_le_mul_right _ h
    _ ≤ ((2*K+3)*K)*K := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hbK) hb'
    _ = _ := by unfold cap; ring

lemma cap_pos {K : ℕ} (h : 0<K) : 0<cap K := by unfold cap; positivity
lemma small {p K : ℕ} (hk : 0<K) (h : 16*(cap K)^2 ≤ p) : cap K<p := by
  have := cap_pos hk
  nlinarith [Nat.le_mul_self (cap K)]
lemma denom_lt {p K b : ℕ} (hb : 0<b) (hK : b ≤ K) (h : 16*(cap K)^2 ≤ p) : b<p := by
  apply lt_of_le_of_lt hK
  apply lt_of_le_of_lt _ (small (hb.trans_le hK) h)
  unfold cap
  nlinarith [Nat.le_mul_self K]

private lemma raw_lt {p b j n : ℕ} (hb : 0<b) (hj : j<b) (hu : num p b j n<p) :
    raw p b j n<p := by
  have h := (coordinates (p:=p) (j:=j) (n:=n) hb).1
  by_contra! hbad
  have h₁ := Nat.mul_le_mul_left b hbad
  have h₂ := Nat.mul_le_mul_right p (show j+1 ≤ b from hj)
  nlinarith only [h,h₁,h₂,hu]

theorem distinct {p K s : ℕ} (hp : p.Prime) (hK : 16*(cap K)^2 ≤ p) :
    Set.InjOn (number p) (keys K s) := by
  rintro ⟨b,j,n⟩ h₁ ⟨d,i,m⟩ h₂ he
  obtain ⟨hb₃,hbK,hb₂,hj,hjb,hjs,hn⟩ := spec.mp h₁
  obtain ⟨hd₃,hdK,hd₂,hi,hid,his,hm⟩ := spec.mp h₂
  have hb : 0<b := by omega
  have hd : 0<d := by omega
  have hT := small (hb.trans_le hbK) hK
  let u := num p b j n
  let v := num p d i m
  have hu := (coordinates (p:=p) (j:=j) (n:=n) hb).1
  have hv := (coordinates (p:=p) (j:=i) (n:=m) hd).1
  change b*raw p b j n=j*p+u at hu
  change d*raw p d i m=i*p+v at hv
  have hud : u*d<p := (cross hb hbK hdK hn.le).trans_lt hT
  have hvb : v*b<p := (cross hd hdK hbK hm.le).trans_lt hT
  have hx := raw_lt hb hj ((Nat.le_mul_of_pos_right u hd).trans_lt hud)
  have hy := raw_lt hd hi ((Nat.le_mul_of_pos_right v hb).trans_lt hvb)
  have hraw : raw p b j n=raw p d i m := by
    change index p b j n = index p d i m at he
    unfold index at he
    rw [hjs,his] at he
    split at he <;> omega
  rw [← hraw] at hv
  have hmod : (u*d : ZMod p) = v*b := by
    have a := congrArg (fun t : ℕ => (t : ZMod p)) hu
    have b' := congrArg (fun t : ℕ => (t : ZMod p)) hv
    simp only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,mul_zero,zero_add] at a b'
    linear_combination (b : ZMod p)*b' - (d : ZMod p)*a
  rw [← Nat.cast_mul,← Nat.cast_mul] at hmod
  have hcross := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt hud,ZMod.val_natCast_of_lt hvb] at hcross
  have hcu := coprime_num (p:=p) (n:=n) hb hjb (small_coprime hp hb (denom_lt hb hbK hK)).symm
  have hcv := coprime_num (p:=p) (n:=m) hd hid (small_coprime hp hd (denom_lt hd hdK hK)).symm
  have hbd : b ∣ d := hcu.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left b v)
  have hdb : d ∣ b := hcv.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left d u)
  obtain rfl := Nat.dvd_antisymm hbd hdb
  have huv : u=v := Nat.eq_of_mul_eq_mul_right hb hcross
  rw [← huv] at hv
  have hji : j=i := Nat.eq_of_mul_eq_mul_right hp.pos (by omega)
  subst i
  have hnm : n=m := by unfold raw at hraw; omega
  subst m
  rfl

#print axioms distinct
end Arxiv.«2501.03234».ThetaRowLabelPacking
