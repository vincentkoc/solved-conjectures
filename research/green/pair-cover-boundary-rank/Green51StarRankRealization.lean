import Green51StarContractionRank

/-! # A complete edge labelling attaining the leading rank bound -/

open scoped Pointwise

open Finset Filter Module Green53ParityThreshold
open scoped BigOperators symmDiff Topology
namespace Green51BoundaryRank

def indicator {v : ℕ} (Y : Finset (Fin v)) : Word v := fun i => if i∈Y then 1 else 0

private theorem indicator_delta {v : ℕ} (A B : Finset (Fin v)) :
    indicator (A ∆ B)=indicator A+indicator B := by
  funext i
  by_cases a : i∈A <;> by_cases b : i∈B <;> simp [indicator,mem_symmDiff,a,b,ZModModule.add_self]

theorem boundary_word {v : ℕ} {Y : Finset (Fin v)} {z : Word v} {k : ℕ}
    (word : Reaches (fun i j => indicator {i,j}) Y z k) : indicator Y=z := by
  induction word with
  | nil => ext i;simp [indicator]
  | edge i j ij => rfl
  | combine a b ha hb => rw [indicator_delta,ha,hb]
  | weaken a b h => exact h

theorem boundary_cost {v : ℕ} (Y : Finset (Fin v)) : weight (indicator Y)=Y.card := by
  have eq : univ.filter (fun i => indicator Y i≠0)=Y := by
    ext i
    by_cases hi : i∈Y <;> simp [indicator,hi]
  exact congrArg Finset.card eq

theorem vertex_labels_dominate (v : ℕ) : Dominates (fun i j : Fin v => indicator {i,j}) := by
  intro Y z k word
  rw [←boundary_word word,boundary_cost]
  omega

theorem asymptotic_rank {v d : ℕ → ℕ} (large : Tendsto v atTop atTop)
    (bound : ∀ s i,s*v i≤(s+1)*d i+s*(4*2^s+1))
    {a : ℝ} (below : a<1) : ∀ᶠ i in atTop,a*(v i:ℝ)≤(d i:ℝ) := by
  obtain ⟨s,hs⟩ := exists_nat_gt (a/(1-a))
  have gap : 0<(s:ℝ)-a*((s:ℝ)+1) := by
    have h := (div_lt_iff₀ (by linarith : 0<1-a)).mp hs
    nlinarith
  obtain ⟨M,hM⟩ := exists_nat_gt (((s*(4*2^s+1):ℕ):ℝ)/((s:ℝ)-a*((s:ℝ)+1)))
  have threshold := (div_lt_iff₀ gap).mp hM
  filter_upwards [large.eventually_ge_atTop M] with i hi
  have H := bound s i
  have H' : (s:ℝ)*(v i:ℝ)≤((s:ℝ)+1)*(d i:ℝ)+((s*(4*2^s+1):ℕ):ℝ) := by exact_mod_cast H
  have hi' : (M:ℝ)≤(v i:ℝ) := by exact_mod_cast hi
  have step := mul_le_mul_of_nonneg_right hi' gap.le
  by_contra! no
  have bad := mul_lt_mul_of_pos_left no (by positivity : 0<(s:ℝ)+1)
  nlinarith

end Green51BoundaryRank

#print axioms Green51BoundaryRank.boundary_word
#print axioms Green51BoundaryRank.boundary_cost
#print axioms Green51BoundaryRank.vertex_labels_dominate
#print axioms Green51BoundaryRank.asymptotic_rank
