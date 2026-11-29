import Green53CovectorTransport

/-! # Binary coordinate columns and fibres of a linear quotient -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

def unit_word {n : ℕ} (j : Fin n) : Cube n := Pi.single j 1
def column {n : ℕ} (g : Frame n) (j : Fin n) := g.symm (unit_word j)

theorem sample_injective (n : ℕ) : Function.Injective (fun g : Frame n => column g) := by
  intro f g equal
  have same : f.symm=g.symm := by
    ext x : 1
    have decomp : ∑ j,x j • unit_word j=x := by
      funext j; simp [unit_word,Finset.sum_apply,Pi.single_apply]
    rw [←decomp,map_sum,map_sum]
    exact sum_congr rfl (fun j _ => by simp only [map_smul]; rw [show f.symm (unit_word j)=g.symm (unit_word j) from congrFun equal j])
  simpa using congrArg LinearEquiv.symm same

def quotient_fibre {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (a : Cube d) :=
  univ.filter fun x => Q x=a

theorem fibre_count {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (onto : Function.Surjective Q) (a : Cube d) :
    (quotient_fibre Q a).card=2^(n-d) := by
  classical
  obtain ⟨p,rfl⟩ := onto a
  let e : Q.ker ≃ quotient_fibre Q (Q p) := {
    toFun := fun x => ⟨p+x.val,mem_filter.mpr ⟨mem_univ _,by rw [map_add,LinearMap.mem_ker.mp x.property,add_zero]⟩⟩
    invFun := fun y => ⟨y.val-p,by rw [LinearMap.mem_ker,map_sub,(mem_filter.mp y.property).2,sub_self]⟩
    left_inv := fun x => by apply Subtype.ext; change p+x.val-p=x.val; abel
    right_inv := fun y => by apply Subtype.ext; change p+(y.val-p)=y.val; abel }
  have dim := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
  calc
    _ = Fintype.card Q.ker := by rw [Fintype.card_congr e,Fintype.card_coe]
    _ = 2^Module.finrank F Q.ker := by simpa using Module.card_eq_pow_finrank (K:=F) (V:=Q.ker)
    _ = _ := by congr 1; omega

theorem allowed_count {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (onto : Function.Surjective Q) (a : Cube d) :
    ((quotient_fibre Q a)ᶜ).card=(2^d-1)*2^(n-d) := by
  have dim := Q.finrank_range_add_finrank_ker
  have le : d≤n := by
    rw [LinearMap.range_eq_top.mpr onto,finrank_top] at dim
    simpa using (Nat.le.intro dim)
  have eqn : (2:ℕ)^n=2^d*2^(n-d) := by rw [←pow_add,Nat.add_sub_of_le le]
  rw [Finset.card_compl,fibre_count Q onto]
  simp only [Fintype.card_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ZMod.card]
  rw [eqn,Nat.sub_mul,one_mul]

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.unit_word
#print axioms Green53MedianAffineBlocking.column
#print axioms Green53MedianAffineBlocking.sample_injective
#print axioms Green53MedianAffineBlocking.quotient_fibre
#print axioms Green53MedianAffineBlocking.fibre_count
#print axioms Green53MedianAffineBlocking.allowed_count
