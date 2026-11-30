import PollockCollisionConic

/-! A cubic value-set lower bound from the collision conic. -/
namespace PollocksConjecture.LocalPairs

open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def values (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F := univ.image cubic

private def fiber (v : F) := univ.filter fun x : F => cubic x = v

private noncomputable def curveFiber (v : F) : Finset (F×F) := by
  classical
  exact (univ.filter (fun z : F×F => onConic z.1 z.2)).filter (fun z => cubic z.1=v)

private theorem off_subset {v : F} : (fiber v).offDiag ⊆ curveFiber v := by
  classical
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
  have a : cubic x=v := (mem_filter.mp hx).2
  have b : cubic y=v := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,off_diagonal ne (a.trans b.symm)⟩,a⟩

private theorem double_fiber {v : F} (sz : (fiber v).card=2) : 3 ≤ (curveFiber v).card := by
  classical
  obtain ⟨x,y,ne,pair⟩ := card_eq_two.mp sz
  have hx : x ∈ fiber v := by simp [pair]
  have hy : y ∈ fiber v := by simp [pair]
  have a : cubic x=v := (mem_filter.mp hx).2
  have b : cubic y=v := (mem_filter.mp hy).2
  have curve := off_diagonal ne (a.trans b.symm)
  have member : -x-y ∈ fiber v := mem_filter.mpr ⟨mem_univ _,(third_root curve).trans a⟩
  rw [pair] at member
  simp only [mem_insert,mem_singleton] at member
  have extra : ∃ z ∈ curveFiber v, z ∉ (fiber v).offDiag := by
    rcases member with h|h
    · have eq : y = -2*x := by linear_combination -h
      have diag : onConic x x := by unfold onConic at *; rw [eq] at curve; linear_combination curve
      exact ⟨(x,x),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,diag⟩,a⟩,by simp⟩
    · have eq : x = -2*y := by linear_combination -h
      have diag : onConic y y := by unfold onConic at *; rw [eq] at curve; linear_combination curve
      exact ⟨(y,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,diag⟩,b⟩,by simp⟩
  obtain ⟨z,hz,nz⟩ := extra
  have sub : insert z (fiber v).offDiag ⊆ curveFiber v := insert_subset hz off_subset
  simpa [card_insert_of_notMem nz,offDiag_card,sz] using card_le_card sub

private theorem fiber_bound (v : F) : 3*(fiber v).card ≤ (curveFiber v).card+3 := by
  by_cases two : (fiber v).card=2
  · have := double_fiber two
    omega
  · have sub := card_le_card (off_subset (v:=v))
    rw [offDiag_card] at sub
    by_cases low : (fiber v).card ≤ 1
    · omega
    · have big : 3 ≤ (fiber v).card := by omega
      have mul := Nat.mul_le_mul_right ((fiber v).card-1) big
      have eq := Nat.sub_add_cancel (show 1 ≤ (fiber v).card by omega)
      nlinarith [congrArg (fun t : ℕ => (fiber v).card*t) eq,
        Nat.sub_le ((fiber v).card*(fiber v).card) (fiber v).card,
        Nat.sub_add_cancel (show (fiber v).card ≤ (fiber v).card*(fiber v).card from
          Nat.le_mul_of_pos_right _ (by omega))]

theorem cubic_image_lower (three : (3:F)≠0) :
    2*Fintype.card F ≤ 3*(values F).card+1 := by
  classical
  let C := (univ : Finset (F×F)).filter fun z => onConic z.1 z.2
  have sx : Fintype.card F = ∑ v ∈ values F, (fiber v).card := by
    simpa [values,fiber] using card_eq_sum_card_image (cubic (F:=F)) (univ : Finset F)
  have sc : C.card = ∑ v ∈ values F, (curveFiber v).card :=
    card_eq_sum_card_fiberwise (f:=fun z : F×F => cubic z.1) (fun z _ => mem_image_of_mem _ (mem_univ z.1))
  have total := sum_le_sum (s:=values F) (fun v _ => fiber_bound v)
  rw [← mul_sum,← sx,sum_add_distrib,← sc] at total
  simp only [sum_const,smul_eq_mul] at total
  have upper : C.card ≤ Fintype.card F+1 := conic_upper three
  omega

#print axioms PollocksConjecture.LocalPairs.cubic_image_lower

end PollocksConjecture.LocalPairs
