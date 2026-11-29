import HosoyaEvenSquareClassCriterion

/-! Exactly four residue classes can contribute to an even Hosoya radical relation. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Finset HosoyaRadicalClasses HosoyaEvenRadicals
open scoped Classical
noncomputable section

def squareCount (E : Type*) [Field E] : ℕ :=
  1+(if ∃ y : E,y^2= -1 then 1 else 0)+(if ∃ y : E,y^2=11 then 1 else 0)+
    (if ∃ y : E,y^2= -11 then 1 else 0)

theorem square_parity_count (E : Type*) [Field E] :
    (univ.filter (fun p : Fin 2 × Fin 2 => ∃ y : E,y^2=(-1)^p.1.val*(11:E)^p.2.val)).card =
      squareCount E := by
  let good := fun p : Fin 2 × Fin 2 => ∃ y : E,y^2=(-1)^p.1.val*(11:E)^p.2.val
  have one : ∃ y : E,y^2=1 := ⟨1,one_pow _⟩
  change (univ.filter good).card=_
  calc
    _ = ∑ p : Fin 2 × Fin 2,if good p then 1 else 0 := by
      rw [←sum_filter good (fun _ => (1:ℕ))];simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two,good,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul,mul_one,neg_one_mul,one,if_true,squareCount]
      omega

theorem num_even_relations {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [Algebra Golden E] [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0<m) {ζ : E} (prim : IsPrimitiveRoot ζ (2*m)) :
    (univ.filter (fun p : Fin (2*m) × Fin (2*m) =>
      ∃ y : E,y^(2*m)=algebraMap Golden E (A^p.1.val*B^p.2.val))).card = squareCount E := by
  let good := fun p : Fin 2 × Fin 2 => ∃ y : E,y^2=(-1)^p.1.val*(11:E)^p.2.val
  let lift := fun i : Fin 2 => (⟨m*i.val,by nlinarith only [Nat.mul_lt_mul_of_pos_left i.isLt hm]⟩ : Fin (2*m))
  let emb := Prod.map lift lift
  have inj : Function.Injective lift := by
    intro i j eq
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hm (congrArg Fin.val eq)
  let full := univ.filter (fun p : Fin (2*m) × Fin (2*m) =>
    ∃ y : E,y^(2*m)=algebraMap Golden E (A^p.1.val*B^p.2.val))
  have h : (univ.filter good).image emb=full := by
    ext p
    simp only [full,mem_image,mem_filter,mem_univ,true_and]
    rw [square_class_criterion hm prim]
    constructor
    · rintro ⟨⟨u,v⟩,sq,rfl⟩
      exact ⟨u.val,v.val,rfl,rfl,sq⟩
    · rintro ⟨u,v,hu,hv,sq⟩
      have small (i : Fin (2*m)) (a : ℕ) (eq : i.val=m*a) : a<2 := by
        by_contra! h
        have b := Nat.mul_le_mul_left m h
        nlinarith only [b,eq,i.isLt]
      exact ⟨(⟨u,small p.1 u hu⟩,⟨v,small p.2 v hv⟩),sq,Prod.ext (Fin.ext hu.symm) (Fin.ext hv.symm)⟩
  change full.card=_
  rw [←h,card_image_of_injective _ (inj.prodMap inj)]
  exact square_parity_count E

#print axioms square_parity_count
#print axioms num_even_relations
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
