import Green51PrescribedImage
import Green51QuotientBits

/-! # The exact full-image criterion at affine dimension two -/

open Finset Module
open scoped Classical Pointwise
namespace Green51QuotientLifts
local notation "F" => ZMod 2

/-- A full d-bit quotient at a prescribed budget occurs at affine cap two
exactly when the d-bit cube itself has a two-basis within the budget. -/
theorem criterion (k d : ℕ) (large : 3 ≤ k) :
    (∃ B : Finset (Fin d → F), B.card≤k ∧ B+B=univ) ↔
      let n := 4*Nat.clog 2 k-2+d
      ∃ (A : Finset (Fin n → F)) (P : (Fin n → F) →ₗ[F] (Fin d → F)),
        A.card=k ∧ (A+A).image P=univ ∧ maxCosetDim F (Fin n → F) (↑(A+A):Set _) = 2 := by
  constructor
  · rintro ⟨B,size,full⟩
    have non : B.Nonempty := by
      by_contra! h
      rw [h] at full
      have mem : (0:Fin d → F) ∈ (∅:Finset (Fin d → F))+(∅:Finset (Fin d → F)) := full ▸ mem_univ _
      simp at mem
    obtain ⟨A,P,sz,_,out,flat⟩ := realize_pattern B non size large
    exact ⟨A,P,sz,out.trans full,flat⟩
  · rintro ⟨A,P,sz,out,_⟩
    exact ⟨A.image P, (card_image_le.trans_eq sz),by rwa [image_add] at out⟩

/-- The union of two complementary axes needs one fewer than 2^(t+1) labels. -/
theorem axes (t : ℕ) : ∃ B : Finset (Fin (2*t) → F),
    B.card+1=2^(t+1) ∧ B+B=univ := by
  let U := Fin t → F
  let V := U×U
  let I : Finset V := univ ×ˢ {0}
  let J : Finset V := {0} ×ˢ univ
  have eq : I ∩ J = {0} := by
    ext p; rcases p with ⟨a,b⟩
    rw [mem_inter,mem_singleton]
    change ((a,b) ∈ (univ:Finset U) ×ˢ {0} ∧ (a,b) ∈ ({0}:Finset U) ×ˢ univ) ↔ (a,b)=(0,0)
    simp only [mem_product,mem_univ,true_and,and_true,mem_singleton,Prod.mk.injEq]
    exact and_comm
  have count := card_union_add_card_inter I J
  have cardU : Fintype.card U=2^t := by simp [U,Fintype.card_pi]
  have cardI : I.card=2^t := by simp [I,cardU]
  have cardJ : J.card=2^t := by simp [J,cardU]
  rw [eq,card_singleton,cardI,cardJ] at count
  have sum : (I∪J)+(I∪J)=univ := eq_univ_of_forall (fun p => by
    have hi : (p.1,0) ∈ I := by simp [I]
    have hj : (0,p.2) ∈ J := by simp [J]
    have ep : (p.1,0)+(0,p.2) = p := Prod.ext (add_zero _) (zero_add _)
    exact ep ▸ add_mem_add (mem_union_left J hi) (mem_union_right I hj))
  let E : V ≃ₗ[F] (Fin (2*t) → F) := LinearEquiv.ofFinrankEq _ _ (by
    change finrank F (U×U) = finrank F (Fin (2*t) → F)
    simp [U,Module.finrank_prod,two_mul])
  refine ⟨(I∪J).image E,?_,?_⟩
  · rw [card_image_of_injective _ E.injective,count,pow_succ];omega
  · rw [←image_add,sum]
    exact image_univ_of_surjective E.surjective

/-- The counting ceiling is attained with largest genuine affine flat of
dimension two, for every power-of-two budget of at least eight. -/
theorem attained (m : ℕ) (bits : 3 ≤ m) :
    ∃ (A : Finset (Fin (6*m-4) → F)) (P : (Fin (6*m-4) → F) →ₗ[F] (Fin (2*m-2) → F)),
      A.card=2^m ∧ (A+A).image P=univ ∧
      maxCosetDim F (Fin (6*m-4) → F) (↑(A+A):Set _) = 2 := by
  have large : 3≤2^m := (show 3≤2^3 by decide).trans (Nat.pow_le_pow_right (by decide) bits)
  obtain ⟨B,sz,full⟩ := axes (m-1)
  have lhs : ∃ B : Finset (Fin (2*m-2) → F), B.card≤2^m ∧ B+B=univ := by
    rw [show 2*m-2=2*(m-1) by omega]
    exact ⟨B,by rw [show m-1+1=m by omega] at sz;omega,full⟩
  have result := (criterion (2^m) (2*m-2) large).mp lhs
  have log : Nat.clog 2 (2^m) = m := Nat.clog_pow 2 m (by decide)
  dsimp only at result
  rw [log,show 4*m-2+(2*m-2)=6*m-4 by omega] at result
  exact result

theorem ceiling {n d m : ℕ} (hm : 2 ≤ m) (A : Finset (Fin n → F)) (sz : A.card=2^m)
    (P : (Fin n → F) →ₗ[F] (Fin d → F)) (full : (A+A).image P=univ) : d≤2*m-2 := by
  have bound := card_image_le (s:=A+A) (f:=P)
  rw [full,card_univ] at bound
  have lo : 2^d ≤ (A+A).card := by simpa [Fintype.card_pi] using bound
  have cnt := binary_pair_bound A
  rw [sz] at cnt
  have lt := (lo.trans cnt).trans_lt (Green51QuotientExamples.pair_bits m hm).2
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
  omega

end Green51QuotientLifts

#print axioms Green51QuotientLifts.criterion
#print axioms Green51QuotientLifts.axes
#print axioms Green51QuotientLifts.attained
#print axioms Green51QuotientLifts.ceiling
