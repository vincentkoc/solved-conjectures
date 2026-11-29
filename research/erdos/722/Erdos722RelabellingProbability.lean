import Erdos722SizeBiasedAtomError

/-! The law of a uniformly relabelled block family, including its finite support. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section

def relabellingAtom {v : ℕ} (D T : Finset (Finset (Fin v))) (j : ℕ) : ℝ :=
  histogram (common D T) j / Fintype.card (Perm (Fin v))

theorem relabellingAtom_nonneg {v : ℕ} (D T : Finset (Finset (Fin v))) (j : ℕ) :
    0≤relabellingAtom D T j := by
  unfold relabellingAtom histogram
  positivity

theorem relabellingAtom_support {v : ℕ} (D T : Finset (Finset (Fin v))) {j : ℕ}
    (above : T.card<j) : relabellingAtom D T j=0 := by
  have never (g : Perm (Fin v)) : common D T g≠j := by
    have h : common D T g≤T.card := card_le_card inter_subset_right
    omega
  simp [relabellingAtom,histogram,never]

theorem relabellingAtom_mass {v : ℕ} (D T : Finset (Finset (Fin v))) :
    (∑ j∈range (T.card+1),relabellingAtom D T j)=1 := by
  simp only [relabellingAtom,←sum_div,histogram]
  rw [sum_comm]
  have mem (g : Perm (Fin v)) : common D T g∈range (T.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_right))
  simp [sum_ite_eq,mem,Fintype.card_ne_zero]

theorem relabellingAtom_hasSum {v : ℕ} (D T : Finset (Finset (Fin v))) :
    HasSum (relabellingAtom D T) 1 := by
  rw [←relabellingAtom_mass D T]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  exact relabellingAtom_support D T (by simpa [Nat.lt_succ_iff] using hj)

def overlapMean {v : ℕ} (k : ℕ) (D T : Finset (Finset (Fin v))) : ℝ :=
  (D.card:ℝ)*T.card/v.choose k

theorem mean_identity {v k : ℕ} {D T : Finset (Finset (Fin v))}
    (d : ∀ A∈D,A.card=k) (t : ∀ B∈T,B.card=k) (fits : k≤v) :
    (∑ g : Perm (Fin v),(common D T g:ℝ)) = overlapMean k D T*Fintype.card (Perm (Fin v)) := by
  have law := common_size_bias d t (fun _ => 1)
  simp only [Fintype.card_fin,mul_one,sum_const,card_univ,nsmul_eq_mul] at law
  have K : (v.choose k:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.choose_pos fits).ne'
  apply (mul_left_cancel₀ K)
  rw [←law,overlapMean]
  field_simp

#print axioms relabellingAtom
#print axioms relabellingAtom_nonneg
#print axioms relabellingAtom_mass
#print axioms relabellingAtom_support
#print axioms relabellingAtom_hasSum
#print axioms overlapMean
#print axioms mean_identity
end
end Erdos722.PoissonOverlap