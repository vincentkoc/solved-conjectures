import ThetaHorizontalRationalArcs
import Mathlib.NumberTheory.PrimesCongruentOne

/-! One progression aligns the horizontal phases indexed by all short divisors. -/
namespace Arxiv.«2501.03234».ThetaPrimorialPrimeRows
open Finset ThetaHorizontalRationalArcs ThetaShortDivisorEuler
noncomputable section

theorem aligned {p d : ℕ} (hd : 0<d) (h : p ≡ 1 [MOD 4*d]) : near p 1 d 1 1 := by
  have hp : (p:ZMod (4*d))=1 := by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 (4*d)).mpr h
  have hn : numerator p 1 d=(-1:ZMod (4*d)) := by simp [numerator,hp]
  have hval : (-1:ZMod (4*d)).val+1=4*d := by
    generalize hv : 4*d=m
    cases m with
    | zero => omega
    | succ b => rw [ZMod.val_neg_one]
  refine ⟨1,by simp,1,?_⟩
  rw [hn,mem_Icc]
  push_cast
  omega

def modulus (n R : ℕ) := 8*n*R^2

theorem inject {p n R : ℕ} (h : p ≡ 1 [MOD modulus n R]) :
    divisorsTo n R ⊆ flagged p 1 R 1 1 := by
  classical
  intro d hd
  obtain ⟨hd,hr⟩ := mem_filter.mp hd
  have hdn := Nat.dvd_of_mem_divisors hd
  have h₄ : 4*d∣modulus n R := by
    apply (Nat.mul_dvd_mul_left 4 hdn).trans
    exact ⟨2*R^2,by unfold modulus;ring⟩
  have hp := Nat.pos_of_mem_divisors hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hr⟩,aligned hp (Nat.ModEq.of_dvd h₄ h)⟩

theorem congruence {p n R : ℕ} (hp : p.Prime)
    (h : p ≡ 1 [MOD modulus n R]) : p%8=1 ∧ R^2<p := by
  have h₈ : 8∣modulus n R := ⟨n*R^2,by unfold modulus;ring⟩
  have h₁ := Nat.ModEq.of_dvd h₈ h
  have h₂ := (Nat.modEq_iff_dvd' hp.one_le).mp h.symm
  have h₃ : R^2∣modulus n R := dvd_mul_left ..
  have h₄ := Nat.le_of_dvd (show 0<p-1 by have := hp.two_le;omega) (h₃.trans h₂)
  have hp₀ := hp.two_le
  have hh : R^2≤p-1 := h₄
  exact ⟨h₁,by omega⟩

#print axioms aligned
#print axioms inject
#print axioms congruence
end
end Arxiv.«2501.03234».ThetaPrimorialPrimeRows
