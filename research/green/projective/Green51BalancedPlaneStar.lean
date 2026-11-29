import Green51TightPlaneProfiles

/-! # The incidence equations at a common point force equal weights -/

namespace Green51AffineRows
open Finset
def through (z:Row) (a:Axis) := univ.filter (fun r:Row =>
  r≠z ∧ hit (axisCol a false) r=hit (axisCol a false) z)

theorem incidence : ∀ z a b,(through z a ∩ through z b).card=if a=b then 3 else 1 := by
  decide +kernel
theorem three_at_point : ∀ z r:Row,r≠z → (univ.filter (fun a:Axis => r∈through z a)).card=3 := by
  decide +kernel

theorem sees_at {o:Profile} {z r:Row} (allRows:∀ a,sees o z a) (ne:r≠z) (a:Axis) :
    sees o r a ↔ r∈through z a := by
  have h : ∀ a b r z,hit (axisCol a b) z=true →
    (hit (axisCol a b) r=true ↔ hit (axisCol a false) r=hit (axisCol a false) z) := by decide +kernel
  rw [through,mem_filter,and_iff_right (mem_univ r),and_iff_right ne]
  exact (and_iff_right (allRows a).1).trans (h a _ r z (allRows a).2)

theorem star_balance {o:Profile} {w:Axis → ℕ} {z:Row} (allRows:∀ a,sees o z a)
    (tight:∀ r,r≠z → Tight o w r) :
    ∃ t:ℕ,(∀ a,w a=t) ∧ ∀ r,r≠z → rowMass o w r=3*t := by
  let m := univ.inf' univ_nonempty (rowMass o w)
  have eq (r:Row) (ne:r≠z) : rowMass o w r=m :=
    Nat.le_antisymm (le_inf' _ _ (fun s _ => tight r ne s)) (inf'_le _ (mem_univ r))
  have total (a:Axis) : 3*m = (∑ b,w b)+2*w a := by
    have card : (through z a).card=3 := by simpa using incidence z a a
    calc
      3*m = ∑ r∈through z a,m := by simp [card]
      _ = ∑ r∈through z a,rowMass o w r :=
        sum_congr rfl (fun r hr => (eq r (mem_filter.mp hr).2.1).symm)
      _ = ∑ r∈through z a,∑ b:Axis,if r∈through z b then w b else 0 := by
        apply sum_congr rfl
        intro r hr
        simp only [rowMass,sees_at allRows (mem_filter.mp hr).2.1]
      _ = ∑ b:Axis,(if a=b then 3 else 1)*w b := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        rw [←sum_filter]
        have rs : (through z a).filter (fun r => r∈through z b)=through z a∩through z b := by
          ext r;simp
        simp [rs,incidence]
      _ = (∑ b,w b)+2*w a := by
        rw [←add_sum_erase _ _ (mem_univ a),←add_sum_erase _ _ (mem_univ a)]
        have same : (∑ b∈univ.erase a,(if a=b then 3 else 1)*w b)=∑ b∈univ.erase a,w b := by
          exact sum_congr rfl (fun b hb => by rw [if_neg (Ne.symm (mem_erase.mp hb).1),one_mul])
        simp only [if_pos rfl,if_true,same]
        omega
  have fixed (a:Axis) : w a=w 0 := by have h := total a;have k := total 0;omega
  refine ⟨w 0,fixed,fun r ne => ?_⟩
  simp only [rowMass,sees_at allRows ne]
  calc
    _ = ∑ b:Axis,if r∈through z b then w 0 else 0 := sum_congr rfl (fun b _ => by rw [fixed b])
    _ = _ := by rw [←sum_filter];simp [three_at_point z r ne]
end Green51AffineRows

#print axioms Green51AffineRows.through
#print axioms Green51AffineRows.incidence
#print axioms Green51AffineRows.three_at_point
#print axioms Green51AffineRows.sees_at
#print axioms Green51AffineRows.star_balance
