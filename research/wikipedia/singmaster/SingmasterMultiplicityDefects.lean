import SingmasterShallowProfile

/-! Values with a representation beyond the first two diagonals. -/
namespace Singmaster.MultiplicityGaps

open Set

def beyond (d t : ℕ) : Prop := ∃ n k : ℕ, d ≤ k ∧ 2*k ≤ n ∧ n.choose k=t

theorem lower_half_mono {n i j : ℕ} (h : i ≤ j) (hj : 2*j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction h with
  | refl => rfl
  | step h ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem row_bound {n k t : ℕ} (hz : (n,k) ∈ Singmaster.solutions t) : n ≤ t := by
  obtain ⟨hk,hkn,eq⟩ := hz
  change 1 ≤ k at hk
  change k < n at hkn
  change n.choose k=t at eq
  rcases le_total (2*k) n with h|h
  · simpa [eq] using lower_half_mono hk h
  · have bound := lower_half_mono (show 1 ≤ n-k by omega) (show 2*(n-k) ≤ n by omega)
    simpa [Nat.choose_symm hkn.le,eq] using bound

theorem finite_solutions (t : ℕ) : (Singmaster.solutions t).Finite := by
  refine ((Set.finite_Iic t).prod (Set.finite_Iic t)).subset ?_
  intro ⟨n,k⟩ h
  have bound := row_bound h
  exact ⟨bound,h.2.1.le.trans bound⟩

private theorem proper_iff (t : ℕ) :
    shallow t ⊂ Singmaster.solutions t ↔ beyond 3 t := by
  constructor
  · intro h
    obtain ⟨⟨n,k⟩,hz,out⟩ := Set.exists_of_ssubset h
    obtain ⟨hk,hkn,eq⟩ := hz
    change 1 ≤ k at hk
    change k < n at hkn
    change n.choose k=t at eq
    have large : 3≤k ∧ 3≤n-k := by
      have hh : ¬ (k ≤ 2 ∨ n-k ≤ 2) := fun a => out ⟨⟨hk,hkn,eq⟩,a⟩
      omega
    by_cases h : 2*k≤n
    · exact ⟨n,k,large.1,h,eq⟩
    · exact ⟨n,n-k,large.2,by omega,(Nat.choose_symm hkn.le).trans eq⟩
  · rintro ⟨n,k,hk,hkn,eq⟩
    refine ⟨fun _ h => h.1, fun h => ?_⟩
    have mem : (n,k) ∈ Singmaster.solutions t := ⟨by omega,by omega,eq⟩
    have small := (h mem).2
    change k ≤ 2 ∨ n-k ≤ 2 at small
    omega

noncomputable def baseline (t : ℕ) : ℕ := by
  classical
  exact if ∃ n : ℕ, n.choose 2=t then 4 else 2

theorem original_defect_iff {t : ℕ} (ht : 6<t) :
    (Singmaster.solutions t).ncard ≠ baseline t ↔ beyond 3 t := by
  classical
  have base : (shallow t).ncard=baseline t := shallow_count ht
  have sub : shallow t ⊆ Singmaster.solutions t := fun _ h => h.1
  rw [← base, ← proper_iff]
  exact ⟨fun h => sub.ssubset_of_ne (fun e => h (congrArg Set.ncard e.symm)),
    fun h => (Set.ncard_lt_ncard h (finite_solutions t)).ne'⟩

theorem tetrahedral_defect {n : ℕ} (hn : 6≤n) :
    (Singmaster.solutions (n.choose 3)).ncard ≠ baseline (n.choose 3) := by
  have h := Nat.choose_le_choose 3 hn
  rw [show Nat.choose 6 3=20 by decide] at h
  exact (original_defect_iff (by omega)).2 ⟨n,3,le_rfl,by omega,rfl⟩

#print axioms Singmaster.MultiplicityGaps.original_defect_iff
#print axioms Singmaster.MultiplicityGaps.tetrahedral_defect

end Singmaster.MultiplicityGaps
