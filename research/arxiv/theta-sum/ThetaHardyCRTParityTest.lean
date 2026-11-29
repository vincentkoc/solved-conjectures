import ThetaHardyCarryAverage

/-! The CRT parity product for an old residue and a moving prime coordinate. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyCRTParityTest
open ThetaHardyAffineParity ThetaHardyCarryAverage

def offset {p c : ℕ} (hc : p.Coprime c) (a : ZMod c) (m : ℕ) : ZMod c :=
  a*↑(ZMod.unitOfCoprime p hc)⁻¹+m
def slope {u p c : ℕ} (hu : u.Coprime c) (hp : p.Coprime c) : (ZMod c)ˣ :=
  -(ZMod.unitOfCoprime u hu)*(ZMod.unitOfCoprime p hp)⁻¹

theorem product {p c u t n : ℕ} (hp : p%2=1) (hu : u%2=1) (huc : u.Coprime c) (hpc : p.Coprime c)
    (a : ZMod c) (hn : n<p*c) (ha : (n:ZMod c)=a) (ht : n%p=(u*t)%p) :
    (parity n:ℝ)*parity t=profile p u (offset hpc a) (slope huc hpc) t := by
  let m := u*t/p
  let j := n/p
  have pp : 0<p := by omega
  have jj : j<c := (Nat.div_lt_iff_lt_mul pp).mpr (hn.trans_eq (Nat.mul_comm ..))
  have H : n+p*m=u*t+p*j := by
    have e := Nat.mod_add_div n p
    rw [ht] at e
    have f := Nat.mod_add_div (u*t) p
    dsimp [m,j]
    omega
  have par : (n+t)%2=(m+j)%2 := by
    have h := congrArg (fun k : ℕ => k%2) H
    simp only [Nat.add_mod,Nat.mul_mod,hp,hu,one_mul,Nat.mod_mod] at h
    omega
  have hsign : parity n*parity t=parity m*parity j := by
    unfold parity
    rw [← pow_add,← pow_add]
    simp only [neg_one_pow_eq_ite,Nat.even_iff,par]
  let v := ZMod.unitOfCoprime p hpc
  have up : ((v⁻¹ : (ZMod c)ˣ) : ZMod c)*(p:ZMod c)=1 := by
    rw [←ZMod.coe_unitOfCoprime p hpc]
    exact v.inv_mul
  have E : (j:ZMod c)=offset hpc a m+(slope huc hpc : ZMod c)*t := by
    apply (ZMod.unitOfCoprime p hpc).isUnit.mul_right_cancel
    have z := congrArg (fun k : ℕ => (k:ZMod c)) H
    push_cast at z
    rw [ha] at z
    simp only [offset,slope,Units.val_mul,Units.val_neg,ZMod.coe_unitOfCoprime]
    change (j:ZMod c)*p=(a*↑v⁻¹+m+(-((u:ℕ):ZMod c)*↑v⁻¹)*t)*p
    linear_combination -z+(a-u*t)*(-up)
  have ev : (offset hpc a m+(slope huc hpc : ZMod c)*t).val=j := by
    rw [← E,ZMod.val_natCast_of_lt jj]
  change (parity n:ℝ)*parity t=(parity m:ℝ)*parity (offset hpc a m+(slope huc hpc : ZMod c)*t).val
  rw [ev]
  exact_mod_cast hsign

theorem conditional {p c u : ℕ} (hp : p%2=1) (hu : u%2=1) (hc : c%2=1)
    (huc : u.Coprime c) (hpc : p.Coprime c) (a : ZMod c) (f : ℕ → ℕ)
    (h : ∀ t<p, f t<p*c ∧ (f t:ZMod c)=a ∧ f t%p=(u*t)%p) :
    |(∑ t ∈ range p,(parity (f t):ℝ)*parity t)-(p:ℝ)/u/c| ≤ u*(2*c+1) := by
  have e := sum_congr (s₁:=range p) rfl (fun t ht =>
    product hp hu huc hpc a (h t (mem_range.mp ht)).1 (h t (mem_range.mp ht)).2.1 (h t (mem_range.mp ht)).2.2)
  rw [e]
  exact correlation (by omega) hu hc _ _

#print axioms product
#print axioms conditional
end Arxiv.«2501.03234».ThetaHardyCRTParityTest
