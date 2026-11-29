import ThetaProfiniteUnits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq

/-! Finite CRT coordinates for the involution that negates just one prime component. -/
namespace Arxiv.«2501.03234».ThetaPrimeCoordinateCRT
open Nat
noncomputable section

def residue {p n : ℕ} (hp : p.Prime) (hn : n≠0) : ℕ :=
  (Nat.chineseRemainder ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)) (ordProj[p] n-1) 1).val

theorem residues {p n : ℕ} (hp : p.Prime) (hn : n≠0) :
    residue hp hn ≡ ordProj[p] n-1 [MOD ordProj[p] n] ∧ residue hp hn ≡ 1 [MOD ordCompl[p] n] :=
  (Nat.chineseRemainder _ _ _).prop

theorem parts {n m p : ℕ} (hm : m≠0) (h : n∣m) : ordProj[p] n∣ordProj[p] m ∧ ordCompl[p] n∣ordCompl[p] m := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨hn,hk⟩ := mul_ne_zero_iff.mp hm
  rw [Nat.ordCompl_mul,Nat.ordProj_mul p hn hk]
  exact ⟨dvd_mul_right ..,dvd_mul_right ..⟩

theorem minus {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u∣v) : v-1 ≡ u-1 [MOD u] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ v),Nat.sub_add_cancel (by omega : 1 ≤ u)]
  exact (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm

theorem glue {n p a b : ℕ} (hp : p.Prime) (hn : n≠0)
    (h : a ≡ b [MOD ordProj[p] n]) (k : a ≡ b [MOD ordCompl[p] n]) : a ≡ b [MOD n] := by
  have H := (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p))).mp ⟨h,k⟩
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at H

theorem compatible {n m p : ℕ} (hp : p.Prime) (hn : n≠0) (hm : m≠0) (h : n∣m) :
    residue hp hm ≡ residue hp hn [MOD n] := by
  obtain ⟨a,b⟩ := parts (p:=p) hm h
  have N := residues hp hn
  have M := residues hp hm
  exact glue hp hn (((M.1.of_dvd a).trans (minus (Nat.ordProj_pos ..) (Nat.ordProj_pos ..) a)).trans N.1.symm) ((M.2.of_dvd b).trans N.2.symm)

theorem square {p n : ℕ} (hp : p.Prime) (hn : n≠0) : residue hp hn*residue hp hn ≡ 1 [MOD n] := by
  let u := ordProj[p] n
  have hu : 0 < u := Nat.ordProj_pos ..
  have E : (u-1)*(u-1) ≡ 1 [MOD u] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ u)]
    simp
  obtain ⟨a,b⟩ := residues hp hn
  exact glue hp hn ((a.mul a).trans E) (by simpa using b.mul b)

#print axioms compatible
#print axioms square
end
end Arxiv.«2501.03234».ThetaPrimeCoordinateCRT
