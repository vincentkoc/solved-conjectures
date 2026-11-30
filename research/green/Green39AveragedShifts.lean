import Mathlib

/-! # Averaging translates of a fixed set of uncovered cyclic residues -/

open Finset
open scoped Classical

namespace Green39AveragedShifts

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def keep (U B : Finset G) (b : G) : Finset G :=
  U.filter fun x => x-b∈B

theorem total (U B : Finset G) : ∑ b : G, (keep U B b).card = U.card*B.card := by
  classical
  have count (x : G) : (univ.filter (fun b : G => x-b∈B)).card = B.card := by
    have eq : univ.filter (fun b : G => x-b∈B) = B.image (fun y => x-y) := by
      ext b
      simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro hit
        exact ⟨x-b,hit,by abel⟩
      · rintro ⟨y,hy,rfl⟩
        simpa using hy
    rw [eq,card_image_of_injective]
    intro a b h
    simpa using h
  calc
    _ = ∑ b : G, ∑ x ∈ U, if x-b∈B then 1 else 0 := by simp only [keep,card_filter]
    _ = ∑ x ∈ U, (univ.filter (fun b : G => x-b∈B)).card := by rw [sum_comm];simp only [card_filter]
    _ = _ := by simp [count]

theorem one_shift (U B : Finset G) : ∃ b : G,
    ((keep U B b).card:ℝ) ≤ U.card*((B.card:ℝ)/Fintype.card G) := by
  classical
  have gp : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have eq : (∑ b : G, ((keep U B b).card:ℝ)) = (U.card:ℝ)*B.card := by exact_mod_cast total U B
  obtain ⟨b,_,best⟩ := exists_le_of_sum_le (s:=(univ : Finset G)) univ_nonempty
    (f:=fun b => ((keep U B b).card:ℝ)) (g:=fun _ => (U.card:ℝ)*(B.card/Fintype.card G))
    (by rw [eq,sum_const,card_univ,nsmul_eq_mul];exact le_of_eq (by field_simp))
  exact ⟨b,best⟩

noncomputable def residual {c : ℕ} (B : Finset G) (v : Fin c → G) : Finset G :=
  univ.filter fun x => ∀ i, x-v i∈B

theorem shifted_power (B : Finset G) (c : ℕ) : ∃ v : Fin c → G,
    ((residual B v).card:ℝ) ≤ Fintype.card G*((B.card:ℝ)/Fintype.card G)^c := by
  induction c with
  | zero => exact ⟨Fin.elim0,by simp [residual]⟩
  | succ c ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨b,hb⟩ := one_shift (residual B v) B
    refine ⟨Fin.cons b v,?_⟩
    have eq : residual B (Fin.cons b v) = keep (residual B v) B b := by
      ext x
      simp [residual,keep,Fin.forall_fin_succ,and_comm]
    rw [eq,pow_succ,←mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_right hv (by positivity))

#print axioms total
#print axioms shifted_power

end Green39AveragedShifts
