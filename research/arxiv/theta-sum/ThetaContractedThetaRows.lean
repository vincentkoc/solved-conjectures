import ThetaContractedOddIndices
import ThetaContractedTriangleMesh

/-! The exact lower triangle retained under the geometric cutoff Yv < u. -/
namespace Arxiv.«2501.03234».ThetaContractedThetaRows
open Finset Real ThetaCotangentTriangle ThetaReciprocalCutoff ThetaNondivisibleCone ThetaDivisibleDiagonal
open ThetaContractedTriangleMesh
noncomputable section

def start (j Y : ℕ) := ThetaContractedOddIndices.cutoff j Y

def retained (p Y : ℕ) := 2/(p:ℝ)*∑ j∈range (p/2),weight p (2*j+1)*
    ∑ k∈range (start j Y),weight p (2*k+1)*(reciprocalSign p (2*j+1) (2*k+1):ℝ)

def tail (p j Y : ℕ) := ∑ k∈Ico (start j Y) (p/2),
    weight p (2*k+1)*(nondivSign p (2*j+1) (2*k+1):ℝ)

def row (p j Y : ℕ) := weight p (2*j+1)/(p:ℝ)*(tail p j Y/p)

theorem original {p Y : ℕ} [Fact p.Prime] (hp : p%2=1) (hY : 0<Y) :
    (S p:ℝ)-retained p Y-divisibleDiagonal p=2*(p:ℝ)*∑ j∈range (p/2),row p j Y := by
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h := S_eq_diagonal_add_offDiagonal hp
  rw [full_strip] at h
  have h₂ : strip p (p/2)=retained p Y+2*(p:ℝ)*∑ j∈range (p/2),row p j Y := by
    unfold strip retained row
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro j hj
    have hK : start j Y≤j := (ThetaContractedOddIndices.edges hY j).2.1
    rw [←sum_range_add_sum_Ico _ (hK.trans (mem_range.mp hj).le),mul_add,mul_add]
    have he : ∑ k∈range (start j Y),weight p (2*k+1)*(nondivSign p (2*j+1) (2*k+1):ℝ)=
        ∑ k∈range (start j Y),weight p (2*k+1)*(reciprocalSign p (2*j+1) (2*k+1):ℝ) := by
      apply sum_congr rfl;intro k hk
      have hnd : ¬2*j+1∣2*k+1 := fun hh => by
        have h₁ := Nat.le_of_dvd (by omega : 0<2*k+1) hh
        have h₂ := (mem_range.mp hk).trans_le hK
        omega
      rw [nondivSign,if_neg hnd]
    rw [he];unfold tail;field_simp
  linarith only [h,h₂]

theorem trivial_tail {p j Y : ℕ} [Fact p.Prime] (hj : j<p/2) (hY : 0<Y) :
    |tail p j Y|≤(p:ℝ)*(2+log Y) := by
  let u := 2*j+1
  have hu : 0<u := by dsimp [u];omega
  have hul : u<p := by dsimp [u];omega
  have hp := (Fact.out : p.Prime)
  have hc : p.Coprime u := hp.coprime_iff_not_dvd.mpr (fun h => hul.not_ge (Nat.le_of_dvd hu h))
  let f := fun k => weight p (2*k+1)*(nondivSign p u (2*k+1):ℝ)
  have A : |∑ k∈Ico (start j Y) j,f k|≤(p:ℝ)*(1+log Y) :=
    cot_band hj hY (ThetaContractedOddIndices.edges hY j).1
  have B : |∑ k∈Ico j (p/2),f k|≤p := by
    simpa [f,u] using numerator_tail (p:=p) (u:=u) (l:=j) (K:=1) (by dsimp [u];omega) (by decide) hc (by simp [u])
  change |∑ k∈Ico (start j Y) (p/2),f k|≤_
  have hK : start j Y≤j := (ThetaContractedOddIndices.edges hY j).2.1
  rw [←sum_Ico_consecutive f hK hj.le]
  exact (abs_add_le ..).trans ((add_le_add A B).trans_eq (by ring))

#print axioms original
#print axioms trivial_tail
end
end Arxiv.«2501.03234».ThetaContractedThetaRows
