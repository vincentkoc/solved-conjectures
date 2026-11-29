import Green53SyndromeInsertionBound
import Green53AlignedBasisDifferences

/-! # Finite-width profile for simultaneous translated Hamming readings -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset
open Green53AlignedBallPatterns (slab fibre mem_slab aligned_readings pattern_slab)
open scoped Classical
variable {J I P : Type*} [Fintype J] [Fintype I] [Fintype P]

theorem box_pattern (W : Submodule F (J → F)) (b : I → (J → F) →ₗ[F] (J → F))
    (π : I → Equiv.Perm J) (agree : ∀ i h, h∈W → ∀ j, b i h j=h (π i j))
    (c : I → J → F) (p : P → J → F) (T w : ℕ) (tp : 0<T) (wp : 0<w)
    (large : 2*(Fintype.card I*Fintype.card P)*Fintype.card J ≤ T^2) :
    2^Fintype.card J ≤ small_box_cost (Fintype.card I*Fintype.card P) T w *
      (pattern_slab b c p (Fintype.card I*Fintype.card P+(w-1)+Module.finrank F ((J → F) ⧸ W))).card := by
  classical
  let V := (J → F) ⧸ W
  letI := Fintype.ofFinite V
  let m := Fintype.card I*Fintype.card P
  let G := pattern_slab b c p (m+(w-1)+Module.finrank F V)
  let Q := W.mkQ
  let e : I×P ≃ Fin m := (Fintype.equivFin _).trans (finCongr (Fintype.card_prod I P))
  obtain ⟨a,reads⟩ := aligned_readings W b π agree c p
  have single (v : V) : (fibre Q v).card ≤ small_box_cost m T w*(G.filter (fun x => Q x=v)).card := by
    let rows := fun i : Fin m => a v (e.symm i)
    have sample := fibre_sample Q W.mkQ_surjective v rows (m+(w-1)) (small_box_cost m T w)
      (fun S => paired_balance (fun i (j : {j // j∉S}) => rows i j.val) T w tp wp
        ((Nat.mul_le_mul_left (2*m) (Fintype.card_subtype_le _)).trans large))
    apply sample.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨fq,ok⟩ := mem_inter.mp hx
    have eq : Q x=v := (mem_filter.mp fq).2
    refine mem_filter.mpr ⟨?_,eq⟩
    refine mem_filter.mpr ⟨mem_univ _,fun i j => ?_⟩
    have r := (mem_slab rows x).1 ok (e (i,j))
    rw [reads]
    change W.mkQ x=v at eq
    rw [eq]
    simpa [rows] using r
  change _ ≤ _*G.card
  have all := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=Q) (fun j _ => mem_univ _)
  have good := card_eq_sum_card_fiberwise (s:=G) (t:=univ) (f:=Q) (fun j _ => mem_univ _)
  rw [good,mul_sum]
  apply (le_of_eq ?_).trans (sum_le_sum fun v _ => single v)
  simpa [fibre,Fintype.card_fun,show Fintype.card F=2 by decide] using all
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.box_pattern
