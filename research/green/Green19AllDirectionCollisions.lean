import Green19FiniteWedgeCounts

/-! Marginal identities for the row, column and sum-coordinate collisions. -/

open Finset Green19TripartiteHoleClosure Green19FiniteWedgeCounts

namespace Green19AllDirectionCollisions

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def row (B : G → G → Prop) (x : G) : ℤ := ∑ y, bit (B x y)
noncomputable def col (B : G → G → Prop) (y : G) : ℤ := ∑ x, bit (B x y)
noncomputable def diag (B : G → G → Prop) (z : G) : ℤ := ∑ x, bit (rowEdge B x z)
noncomputable def size (B : G → G → Prop) : ℤ := ∑ x, row B x

theorem sum_row_edge (B : G → G → Prop) (x : G) : (∑ z, bit (rowEdge B x z))=row B x :=
  (Equiv.subRight x).sum_comp (fun y => bit (B x y))

theorem sum_col_edge (B : G → G → Prop) (y : G) : (∑ z, bit (colEdge B y z))=col B y :=
  (Equiv.subRight y).sum_comp (fun x => bit (B x y))

theorem diag_col (B : G → G → Prop) (z : G) : (∑ y, bit (colEdge B y z))=diag B z := by
  unfold diag
  refine Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun y => ?_)
  simp [rowEdge,colEdge]

omit [AddCommGroup G] in
theorem col_total (B : G → G → Prop) : (∑ y, col B y)=size B := by
  unfold col size row
  rw [sum_comm]

theorem diag_total (B : G → G → Prop) : (∑ z,diag B z)=size B := by
  unfold diag
  rw [sum_comm]
  simp only [sum_row_edge,size]

theorem pair_xy_xz (B : G → G → Prop) :
    triple (fun x y z => bit (B x y)*bit (rowEdge B x z))=∑ x, (row B x)^2 := by
  simp only [triple,← mul_sum,sum_row_edge,← sum_mul,sq,row]

theorem pair_xy_yz (B : G → G → Prop) :
    triple (fun x y z => bit (B x y)*bit (colEdge B y z))=∑ y, (col B y)^2 := by
  unfold triple
  rw [sum_comm]
  simp only [← mul_sum,sum_col_edge,← sum_mul,sq,col]

theorem pair_xz_yz (B : G → G → Prop) :
    triple (fun x y z => bit (rowEdge B x z)*bit (colEdge B y z))=∑ z, (diag B z)^2 := by
  unfold triple
  calc _ = ∑ x, ∑ z, ∑ y, bit (rowEdge B x z)*bit (colEdge B y z) :=
             sum_congr rfl (fun _ _ => sum_comm)
       _ = _ := by
             rw [sum_comm]
             simp only [← mul_sum,diag_col,← sum_mul,sq,diag]

theorem singles (B : G → G → Prop) :
    triple (fun x y z => bit (B x y)+bit (rowEdge B x z)+bit (colEdge B y z)) =
      3*(Fintype.card G:ℤ)*size B := by
  simp only [triple,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_col_edge,sum_row_edge,
    ← mul_sum,col_total]
  change (Fintype.card G:ℤ)*size B + (Fintype.card G:ℤ)*(∑ x,row B x) +
    (Fintype.card G:ℤ)*size B=_
  unfold size
  ring

noncomputable def allCorners (B : G → G → Prop) : ℤ :=
  triple (fun x y z => bit (¬B x y ∧ ¬rowEdge B x z ∧ ¬colEdge B y z))

theorem exact_identity (B : G → G → Prop) :
    3*allCorners B+9*(Fintype.card G:ℤ)*size B =
      3*(Fintype.card G:ℤ)^3+2*((∑ x,(row B x)^2)+(∑ y,(col B y)^2)+(∑ z,(diag B z)^2))+bad B := by
  have h := congrArg (fun F : G → G → G → ℤ => triple F) (funext (fun x => funext (fun y =>
    funext (fun z => local_count (B x y) (rowEdge B x z) (colEdge B y z)))))
  simp only [triple,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  have sing := singles B
  simp only [triple,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at sing
  have a := pair_xy_xz B
  have b := pair_xy_yz B
  have c := pair_xz_yz B
  simp only [triple,← mul_sum] at a b c
  unfold allCorners bad triple
  linarith only [h,sing,a,b,c]

end Green19AllDirectionCollisions
