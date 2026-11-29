import Green51GradedCubesAndTriangles
import Green51SelectedOuterRows

/-! # Nonsumsets containing a hyperplane by outside size -/

open scoped Pointwise

namespace Green51DirectionProfiles
open Green51DirectionCounts Green51EventCounts Green51ProfileLaws Finset Polynomial
open scoped Pointwise Polynomial Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem two_size_total (q k : ℕ) (order : Fintype.card G=8*q) :
    total (dirs G) (menu G {k}) miss 2 = (dirs G).card.choose 2 * (squareP^(2*q)).coeff k := by
  calc
    _ = ∑ _T ∈ (dirs G).powersetCard 2, (squareP^(2*q)).coeff k := by
      unfold total
      apply sum_congr rfl
      intro T hT
      obtain ⟨sub,ct⟩ := mem_powersetCard.mp hT
      obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp ct
      have hu := (mem_erase.mp (sub (mem_insert_self _ _))).1
      have hv := (mem_erase.mp (sub (mem_insert_of_mem (mem_singleton_self _)))).1
      rw [← two_at_size hu hv uv (2*q) k (by omega)]
      congr 1
      ext B
      simp [menu,miss,and_comm,and_left_comm]
    _ = _ := by simp

theorem three_size_total (q k : ℕ) (order : Fintype.card G=8*q) :
    total (dirs G) (menu G {k}) miss 3 ≤ (dirs G).card.choose 3 * (cubeP^q).coeff k := by
  calc
    _ ≤ ∑ _T ∈ (dirs G).powersetCard 3, (cubeP^q).coeff k := by
      unfold total
      apply sum_le_sum
      intro T hT
      obtain ⟨sub,ct⟩ := mem_powersetCard.mp hT
      obtain ⟨u,v,z,uv,uz,vz,rfl⟩ := card_eq_three.mp ct
      have hu := (mem_erase.mp (sub (mem_insert_self _ _))).1
      have hv := (mem_erase.mp (sub (mem_insert_of_mem (mem_insert_self _ _)))).1
      have hz := (mem_erase.mp (sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).1
      apply le_trans _ (three_at_size_le hu hv hz uv uz vz q k order)
      apply le_of_eq
      congr 1
      ext B
      simp [menu,miss,and_comm,and_left_comm,and_assoc]
    _ = _ := by simp

theorem graded_exception_count (q k : ℕ) (order : Fintype.card G=8*q) :
    let h := 8*q
    let n := (selected G {k}).card + (if k=0 then 1 else 0)
    let s := (h-1).choose 2 * (squareP^(2*q)).coeff k
    (h-1) * (4*q).choose k * 2^k ≤ n+s ∧
      n+s ≤ (h-1) * (4*q).choose k * 2^k + (h-1).choose 3 * (cubeP^q).coeff k := by
  dsimp only
  have pos : 0 < Fintype.card G := Fintype.card_pos
  have large : 1 < Fintype.card G := by omega
  have half : Fintype.card G / 2 = 4*q := by omega
  have ds : (dirs G).card=8*q-1 := by simp [dirs,order]
  have h := short_bonferroni (dirs G) (menu G {k}) miss
  rw [first_menu,event_row_count large,←selected_card,two_size_total q k order,ds,half] at h
  have tri := three_size_total q k order
  rw [ds] at tri
  simp only [Green51ProfileLaws.weight,sum_singleton,mem_singleton,
    show (0=k)=(k=0) from propext eq_comm, ←mul_assoc] at h
  exact ⟨h.1,h.2.trans (Nat.add_le_add_left tri _)⟩

end Green51DirectionProfiles

#print axioms Green51DirectionProfiles.two_size_total
#print axioms Green51DirectionProfiles.three_size_total
#print axioms Green51DirectionProfiles.graded_exception_count
