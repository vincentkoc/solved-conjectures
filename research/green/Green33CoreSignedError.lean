import Green33OddResidualMass

/-! Signed error in the ordered and diagonal sum counts of a reflected
core. The total variation is bounded by the number of holes. -/
namespace Green33CoreSpectrum
open Finset Green33ReflectionRigidity Green33OddResidual Green33Multiplicity
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def signedError (C : Finset G) (c s:G) : ℝ :=
  (reps C s:ℝ)+diagonalReps C s-2-(if s=c then (C.card:ℝ) else 0)

omit [Fintype G] in
private theorem at_covered (C : Finset G) {s:G} (hs:s∈C+C) :
    2≤reps C s+diagonalReps C s := by
  obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp hs
  have p:(a,b)∈(C ×ˢ C).filter (fun v:G×G=>v.1+v.2=s) := by simp [ha,hb,eq]
  by_cases same:a=b
  · subst b
    exact Nat.add_le_add (show 1≤reps C s from card_pos.mpr ⟨_,p⟩)
      (show 1≤diagonalReps C s from card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,eq⟩⟩)
  · have r:(b,a)∈(C ×ˢ C).filter (fun v:G×G=>v.1+v.2=s) := by simp [ha,hb,←eq,add_comm]
    have two:1<reps C s:=one_lt_card.mpr ⟨_,p,_,r,fun e=>same (congrArg Prod.fst e)⟩
    omega

/-- Subtract two at every output and the whole core size at its reflection
center. Only holes and the center can contribute negative error. -/
theorem error_norm (C : Finset G) (c:G) (stable:reflectedPart C c=C) :
    ∑ s:G,|signedError C c s| ≤
      (C.card:ℝ)^2-2*Fintype.card G+4*(univ\(C+C)).card+4 := by
  let H:=univ\(C+C)
  have central : reps C c=C.card := by rw [←card_reflectedPart,stable]
  have per (s:G) (_:s∈univ) : |signedError C c s|≤signedError C c s+
      (if s∈H then (4:ℝ) else 0)+(if s=c then (4:ℝ) else 0) := by
    by_cases eq:s=c
    · subst s
      simp only [signedError,central]
      split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith only [Nat.cast_nonneg (α:=ℝ) (diagonalReps C c)]
    · simp only [signedError,if_neg eq,sub_zero,add_zero]
      by_cases hs:s∈C+C
      · have nh:s∉H:=fun m=>(mem_sdiff.mp m).2 hs
        have nn : (2:ℝ)≤(reps C s:ℝ)+diagonalReps C s := by exact_mod_cast at_covered C hs
        rw [if_neg nh,add_zero,abs_of_nonneg (by linarith only [nn])]
      · rw [if_pos (show s∈H from mem_sdiff.mpr ⟨mem_univ _,hs⟩)]
        apply abs_le.mpr
        constructor <;> linarith only [Nat.cast_nonneg (α:=ℝ) (reps C s),Nat.cast_nonneg (α:=ℝ) (diagonalReps C s)]
  have diag:(∑ s:G,diagonalReps C s)=C.card := by
    simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter C (univ:Finset G) (fun a=>a+a)
  have dr:(∑ s:G,(diagonalReps C s:ℝ))=C.card := by exact_mod_cast diag
  have rr:(∑ s:G,(reps C s:ℝ))=(C.card:ℝ)^2 := by exact_mod_cast sum_counts C
  have mass : (∑ s:G,signedError C c s)=(C.card:ℝ)^2-2*Fintype.card G := by
    simp only [signedError,sum_sub_distrib,sum_add_distrib,rr,dr,sum_const,card_univ,nsmul_eq_mul]
    simp;ring
  have holes : (∑ s:G,if s∈H then (4:ℝ) else 0)=4*(H.card:ℝ) := by
    rw [←sum_filter]
    simp [mul_comm]
  have all:=sum_le_sum per
  simpa only [sum_add_distrib,mass,holes,sum_ite_eq',mem_univ,if_true] using all


omit [AddCommGroup G] in
private theorem weight {α : Type*} (B : Finset α) (f:α→G) (w:G→ℂ) :
    (∑ s:G,((B.filter fun a=>f a=s).card:ℂ)*w s)=∑ a∈B,w (f a) := by
  simp only [card_eq_sum_ones,Nat.cast_sum,sum_mul,sum_filter]
  rw [sum_comm]
  simp

/-- A nontrivial character sees a nearly constant centered quadratic
relation, with an explicit error from the missing sums. -/
theorem character_law (C : Finset G) (c:G) (stable:reflectedPart C c=C)
    (χ:AddChar G ℂ) (nz:χ≠0) :
    ‖(∑ a∈C,χ a)^2+(∑ a∈C,(χ+χ) a)-(C.card:ℂ)*χ c‖ ≤
      (C.card:ℝ)^2-2*Fintype.card G+4*(univ\(C+C)).card+4 := by
  have r:(∑ s:G,(reps C s:ℂ)*χ s)=(∑ a∈C,χ a)^2 := by
    unfold reps
    rw [weight]
    simp only [sum_product,χ.map_add_eq_mul,pow_two,sum_mul,mul_sum]
    exact sum_comm
  have d:(∑ s:G,(diagonalReps C s:ℂ)*χ s)=∑ a∈C,(χ+χ) a := by
    unfold diagonalReps
    rw [weight]
    simp [χ.map_add_eq_mul,AddChar.add_apply]
  have point (s:G) : (signedError C c s:ℂ)*χ s =
      (reps C s:ℂ)*χ s+(diagonalReps C s:ℂ)*χ s-2*χ s-
        (if s=c then (C.card:ℂ)*χ s else 0) := by
    by_cases eq:s=c <;> simp [signedError,eq] <;> ring
  have id:=sum_congr (s₁:=univ) rfl (fun s _=>point s)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,r,d,←mul_sum,
    AddChar.sum_eq_zero_iff_ne_zero.mpr nz,mul_zero,sub_zero] at id
  simp only [sum_ite_eq',mem_univ,if_true] at id
  rw [←id]
  calc
    _ ≤ ∑ s:G,‖(signedError C c s:ℂ)*χ s‖ := norm_sum_le ..
    _ = ∑ s:G,|signedError C c s| := by simp
    _ ≤ _ := error_norm C c stable

#print axioms character_law

#print axioms error_norm
end Green33CoreSpectrum
