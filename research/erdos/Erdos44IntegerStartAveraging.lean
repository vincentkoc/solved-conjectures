import Erdos44TranslatedBlockCollisions
import Erdos44CyclicEdgeRotation

/-! One old element and the three block coordinates determine the integer
start. The possible starts sweep a whole interval close to the block length. -/

open Finset Erdos44TranslatedBlockCollisions Erdos44CyclicEdgeRotation

namespace Erdos44IntegerStartAveraging

def starts (Q W : ℕ) := Ico (Q-2*W) (Q-W)

theorem total_offenders {A S : Finset ℕ} {Q W N : ℕ} (sub : S⊆range Q)
    (old : ∀ a∈A,a≤N) (hn : N≤W) :
    (∑ t∈starts Q W,(offenders A S t).card) ≤ A.card*((S∩edge Q (3*W)).card)^3 := by
  classical
  let E := S∩edge Q (3*W)
  let P := ((starts Q W)×ˢS).filter (fun v => v.2∈offenders A S v.1)
  let Z := A×ˢ(E×ˢ(E×ˢE))
  have pick (v : ℕ×ℕ) (h : v∈P) : ∃ w∈Z,
      w.2.1=v.2 ∧ w.1+w.2.1=v.1+w.2.2.1+w.2.2.2 := by
    obtain ⟨tv,hx⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨a,ha,y,hy,z,hz,eq⟩ := (mem_filter.mp (mem_filter.mp h).2).2
    have oa := old a ha
    have low := (mem_Ico.mp tv).1
    have ub := mem_range.mp (sub hx)
    have ex : v.2∈E := mem_inter.mpr ⟨hx,mem_union_right _ (mem_Ico.mpr ⟨by omega,ub⟩)⟩
    have ey : y∈E := mem_inter.mpr ⟨hy,mem_union_left _ (mem_range.mpr (by omega))⟩
    have ez : z∈E := mem_inter.mpr ⟨hz,mem_union_left _ (mem_range.mpr (by omega))⟩
    exact ⟨(a,v.2,y,z),mem_product.mpr ⟨ha,mem_product.mpr ⟨ex,mem_product.mpr ⟨ey,ez⟩⟩⟩,rfl,eq⟩
  let f := fun v : ℕ×ℕ => if h : v∈P then (pick v h).choose else (0,0,0,0)
  have spec (v : ℕ×ℕ) (h : v∈P) : f v∈Z ∧ (f v).2.1=v.2 ∧
      (f v).1+(f v).2.1=v.1+(f v).2.2.1+(f v).2.2.2 := by
    simpa only [f,dif_pos h] using (pick v h).choose_spec
  have cap : P.card≤Z.card := by
    apply card_le_card_of_injOn f (fun v hv => (spec v hv).1)
    intro v hv w hw eq
    have a := (spec v hv).2
    have b := (spec w hw).2
    rw [eq] at a
    exact Prod.ext (by omega) (by omega)
  have cnt : P.card=∑ t∈starts Q W,(offenders A S t).card := by
    simp only [P,card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro t ht
    simp only [offenders,mem_filter,sum_filter]
    apply sum_congr rfl
    intro x hx
    simp only [hx,true_and]
  rw [←cnt]
  simpa only [Z,card_product,E,pow_succ,pow_zero,one_mul,mul_assoc] using cap

theorem good_start {A S : Finset ℕ} {Q W N : ℕ} (sub : S⊆range Q)
    (old : ∀ a∈A,a≤N) (hn : N≤W) (qw : 2*W≤Q) (hw : 0<W) :
    ∃ T∈starts Q W, W*(offenders A S T).card ≤ A.card*((S∩edge Q (3*W)).card)^3 := by
  let J := starts Q W
  have count : J.card=W := by dsimp [J,starts]; rw [Nat.card_Ico]; omega
  have ne : J.Nonempty := card_pos.mp (count ▸ hw)
  by_contra! h
  have sum := sum_lt_sum_of_nonempty (s:=J) ne (fun t ht => h t ht)
  simp only [sum_const,count,nsmul_eq_mul,←mul_sum] at sum
  have cap := Nat.mul_le_mul_left W (total_offenders sub old hn)
  exact (not_lt_of_ge cap) sum

end Erdos44IntegerStartAveraging
