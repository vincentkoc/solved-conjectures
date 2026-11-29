import Green33MooreLeeGeometry

/-! Exact second moment for the doubled dilation; overlap controls the
fourfold dilation, including in groups with five-torsion. -/
namespace Green33FiniteMoore
open Finset Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit
open Green33TopOrders Green33EvenOrderDefect Green33DilatedProfile Green33CrossDilation
open Green33OddResidual Green33TailEnergy
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem moment_overlap (D : Finset G) (st : reflectedPart D 0=D)
    (prof : exact D) (φ : G →+ G) (bij : Function.Bijective φ) :
    (∑ z:G,(labeled D D φ z:ℤ)^2) + 4*D.card =
      (D.card:ℤ)^2 + 4*Fintype.card G +
        ∑ z:G, if z=0 then 0 else (diagonalReps D z:ℤ)*diagonalReps D (φ z) := by
  let d (z:G) : ℤ := diagonalReps D z
  let h (z:G) : ℤ := diffReps D z
  have val (z:G) : h z+d z = if z=0 then (D.card:ℤ)+1 else 2 := by
    dsimp only [h,d]
    rw [shifted_diff D 0 st,zero_add]
    exact_mod_cast prof z
  have hz : h 0 = D.card := by dsimp only [h]; rw [shifted_diff D 0 st,zero_add,←card_reflectedPart,st]
  have dz : d 0=1 := by have e := val 0; simpa [hz] using e
  have dm : (∑ z:G,d z) = D.card := by
    dsimp only [d]; exact_mod_cast (show (∑ z:G,diagonalReps D z)=D.card by
      simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter D univ (fun a:G=>a+a))
  have perm : (∑ z:G,d (φ z)) = D.card := by
    rw [←dm];exact Fintype.sum_equiv (Equiv.ofBijective φ bij) _ _ (fun _=>rfl)
  have en : (∑ z:G,(labeled D D φ z:ℤ)^2)=∑ z:G,h z*h (φ z) := by
    dsimp only [h];exact_mod_cast labeled_energy D D φ
  have point (z:G) : h z*h (φ z)+2*d z+2*d (φ z) =
      (if z=0 then (D.card:ℤ)^2 else 0)+4+(if z=0 then 0 else d z*d (φ z)) := by
    by_cases e : z=0
    · subst z;simp [hz,dz,pow_two]; ring
    have ne : φ z≠0 := fun eq => e (bij.1 (eq.trans φ.map_zero.symm))
    have a := val z;have b := val (φ z)
    rw [if_neg e] at a;rw [if_neg ne] at b
    rw [if_neg e,if_neg e]
    rw [show h z=2-d z by omega,show h (φ z)=2-d (φ z) by omega]
    ring
  have total := sum_congr (s₁:=univ) rfl (fun z _=>point z)
  simp only [sum_add_distrib,←mul_sum,dm,perm,sum_ite_eq',mem_univ,if_true,
    sum_const,card_univ,nsmul_eq_mul,←en] at total
  change _ = _ + _ + ∑ z:G, if z=0 then 0 else d z*d (φ z)
  linarith

theorem lee_moments (D : Finset G) (st : reflectedPart D 0=D)
    (prof : exact D) (two : Function.Bijective (twice:G→G)) (zero : (0:G)∈D)
    (size : 2*Fintype.card G=D.card^2+1) :
    (∑ z:G,(dilated D z:ℤ)^2) = 3*(D.card:ℤ)^2-4*D.card+2 ∧
    (∑ z:G,(slopeCount D fourfold z:ℤ)^2) ≤ 3*(D.card:ℤ)^2-3*D.card+1 := by
  have sz : 2*(Fintype.card G:ℤ)=(D.card:ℤ)^2+1 := by exact_mod_cast size
  have one (z:G) : diagonalReps D z≤1 := card_le_one.mpr fun x hx y hy =>
    two.1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have d0 : diagonalReps D 0=1 := by
    have pos : 0<diagonalReps D 0 := card_pos.mpr ⟨0,mem_filter.mpr ⟨zero,zero_add 0⟩⟩
    have := one 0; omega
  constructor
  · have ov := moment_overlap D st prof (doubling G) two
    have vanish (z:G) :
        (if z=0 then 0 else (diagonalReps D z:ℤ)*diagonalReps D (doubling G z))=0 := by
      split_ifs with e
      · rfl
      exact_mod_cast diagonal_double_product prof two.1 zero e
    simp only [vanish,sum_const_zero,add_zero] at ov
    have eq (z:G) : labeled D D (doubling G) z=dilated D z := double_count D z
    simp only [eq] at ov
    linarith
  · let φ := (doubling G).comp (doubling G)
    have ov := moment_overlap D st prof φ (two.comp two)
    have bd (z:G) : (if z=0 then 0 else (diagonalReps D z:ℤ)*diagonalReps D (φ z)) ≤
        (diagonalReps D z:ℤ) - (if z=0 then 1 else 0) := by
      split_ifs with e
      · simp [e,d0]
      have b : (diagonalReps D (φ z):ℤ)≤1 := by exact_mod_cast one (φ z)
      simpa using mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (diagonalReps D z): (0:ℤ) ≤ _)
    have bound := sum_le_sum (s:=univ) (fun z _=>bd z)
    have dm : (∑ z:G,(diagonalReps D z:ℤ))=D.card := by
      exact_mod_cast (show (∑ z:G,diagonalReps D z)=D.card by
        simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter D univ (fun a:G=>a+a))
    simp only [sum_sub_distrib,dm,sum_ite_eq',mem_univ,if_true] at bound
    change (∑ z:G,(labeled D D φ z:ℤ)^2) ≤ _
    linarith

#print axioms moment_overlap
#print axioms lee_moments
end Green33FiniteMoore
