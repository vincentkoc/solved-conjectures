import ThetaNondivisibleCone

/-! The upper triangle with the exact divisible diagonal removed, row by row. -/
namespace Arxiv.«2501.03234».ThetaUpperOpenRows
open Finset Real ThetaNondivisibleCone ThetaCotangentTriangle ThetaDivisibleDiagonal ThetaReciprocalCutoff
noncomputable section

def tail (p j : ℕ) := ∑ k∈Ico j (p/2),
  weight p (2*k+1)*(nondivSign p (2*j+1) (2*k+1):ℝ)
def row (p j : ℕ) := weight p (2*j+1)/(p:ℝ)*(tail p j/p)

theorem exact_sum {p : ℕ} [Fact p.Prime] (ho : p%2=1) :
    upperTriangle p-divisibleDiagonal p=2*(p:ℝ)*∑ j∈range (p/2),row p j := by
  have hp : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h := S_eq_diagonal_add_offDiagonal ho
  rw [S_eq_triangles ho,full_strip] at h
  have hsplit : strip p (p/2) = lowerTriangle p+2*(p:ℝ)*∑ j∈range (p/2),row p j := by
    unfold strip lowerTriangle row
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro j hj
    have hj' := mem_range.mp hj
    rw [←sum_range_add_sum_Ico _ hj'.le,mul_add,mul_add]
    have he : ∑ k∈range j,weight p (2*k+1)*(nondivSign p (2*j+1) (2*k+1):ℝ)=
        ∑ k∈range j,weight p (2*k+1)*(reciprocalSign p (2*j+1) (2*k+1):ℝ) := by
      apply sum_congr rfl;intro k hk
      have hnd : ¬2*j+1∣2*k+1 := fun hh => by
        have h₁ := Nat.le_of_dvd (by omega : 0<2*k+1) hh
        have h₂ := mem_range.mp hk
        omega
      rw [nondivSign,if_neg hnd]
    rw [he];unfold tail;field_simp
  linarith only [h,hsplit]

theorem trivial {p j : ℕ} [Fact p.Prime] (hj : j<p/2) :
    |row p j|≤1/(2*(j:ℝ)+1) := by
  let u := 2*j+1
  have hu : 0<u := by dsimp [u];omega
  have hul : u<p := by dsimp [u];omega
  have hp := (Fact.out : p.Prime)
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hc : p.Coprime u := hp.coprime_iff_not_dvd.mpr (fun h => hul.not_ge (Nat.le_of_dvd hu h))
  have hT : |tail p j|≤p := by
    simpa [tail,u] using numerator_tail (p:=p) (u:=u) (l:=j) (K:=1) (by dsimp [u];omega) (by decide) hc (by simp [u])
  have hu' : 0<(u:ℝ) := Nat.cast_pos.mpr hu
  have hw : weight p u/p≤1/(u:ℝ) := by
    rw [div_le_div_iff₀ hp' hu'];simpa only [one_mul] using (le_div_iff₀ hu').mp (weight_le hu hul)
  have htail : |tail p j/p|≤1 := by rw [abs_div,abs_of_pos hp',div_le_one hp'];exact hT
  change |weight p u/p*(tail p j/p)|≤_
  rw [abs_mul,abs_of_nonneg (div_nonneg (weight_pos hu hul).le hp'.le)]
  apply (mul_le_mul hw htail (abs_nonneg _) (by positivity)).trans_eq
  simp [u]

#print axioms exact_sum
#print axioms trivial
end
end Arxiv.«2501.03234».ThetaUpperOpenRows
