import RunnerPlaneCount
import RunnerShortRelationBound

/-! Group primitive relation planes by the magnitude and position of a largest coefficient. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset

noncomputable def shell {k : ℕ} (i : Fin (k+1)) (A : ℕ) : Finset (Fin (k+1) → ℤ) := by
  classical
  exact (Fintype.piFinset (fun j => if j=i then {(A:ℤ),-(A:ℤ)} else Icc (-(A:ℤ)) A)).filter primitiveRow

theorem shell_card {k A : ℕ} (i : Fin (k+1)) : (shell i A).card≤2*(2*A+1)^k := by
  classical
  unfold shell
  apply (card_filter_le ..).trans
  rw [Fintype.card_piFinset,← mul_prod_erase univ _ (mem_univ i)]
  simp only [eq_self,ite_true]
  have hi : ({(A:ℤ),-(A:ℤ)}:Finset ℤ).card≤2 := card_insert_le .. |>.trans (by simp)
  have hc : (Icc (-(A:ℤ)) A).card=2*A+1 := by
    rw [Int.card_Icc]
    omega
  apply Nat.mul_le_mul hi
  apply le_of_eq
  calc
    _ = ∏ _j∈univ.erase i,(Icc (-(A:ℤ)) A).card := by
      apply prod_congr rfl
      intro j hj
      rw [if_neg (mem_erase.mp hj).1]
    _ = _ := by simp [hc]

theorem shell_info {k A : ℕ} {i : Fin (k+1)} {b : Fin (k+1) → ℤ}
    (hb : b∈shell i A) : primitiveRow b ∧ A=(b i).natAbs := by
  classical
  obtain ⟨h,hp⟩ := mem_filter.mp hb
  have hi := Fintype.mem_piFinset.mp h i
  simp only [eq_self,ite_true,mem_insert,mem_singleton] at hi
  rcases hi with h|h <;> simp [h,hp]

theorem relation_cover {k N M : ℕ} (v : Fin (k+1) → ℕ) (hv : v∈box (k+1) N)
    (hn : ¬separated (fun i => (v i:ℤ)) M) :
    ∃ A∈Icc 1 (2*M), ∃ i : Fin (k+1), ∃ b∈shell i A,v∈plane N b := by
  classical
  obtain ⟨b,hp,hshort,he⟩ := short_primitive _ hn
  obtain ⟨i,_,hmax⟩ := exists_max_image univ (fun j => (b j).natAbs) (by simp)
  let A := (b i).natAbs
  have ha : 1≤A := by
    by_contra! hz
    apply primitive_nonzero hp
    funext j
    have hh := hmax j (mem_univ _)
    change (b j).natAbs≤A at hh
    exact Int.natAbs_eq_zero.mp (by omega)
  have hab : A≤2*M := by
    have hi := mem_Icc.mp (hshort i)
    have he : |b i|≤2*(M:ℤ) := abs_le.mpr hi
    rw [← Int.natCast_natAbs] at he
    exact_mod_cast he
  refine ⟨A,mem_Icc.mpr ⟨ha,hab⟩,i,b,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hp⟩,
    mem_filter.mpr ⟨hv,he⟩⟩
  intro j
  split_ifs with h
  · subst j
    have hAbs : (A:ℤ)=|b i| := Int.natCast_natAbs _
    simp only [mem_insert,mem_singleton]
    rcases le_total 0 (b i) with hl|hr
    · left
      rwa [abs_of_nonneg hl,eq_comm] at hAbs
    · right
      rw [abs_of_nonpos hr] at hAbs
      omega
  · have hm := hmax j (mem_univ _)
    have hh : |b j|≤(A:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hm
    exact mem_Icc.mpr (abs_le.mp hh)

#print axioms LonelyRunnerConjecture.HalfScale.shell_card
#print axioms LonelyRunnerConjecture.HalfScale.relation_cover

end LonelyRunnerConjecture.HalfScale
