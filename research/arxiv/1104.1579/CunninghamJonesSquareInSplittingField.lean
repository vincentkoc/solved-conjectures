import CunninghamJonesParameterDiscriminant

/-! The signed product of all differences of indexed roots is a square, with multiplicities. -/
namespace CunninghamChain.JonesDiscriminantRank
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

def differences (s : Multiset K) := (s.map (fun x => ((s.erase x).map (x-·)).prod)).prod

theorem differences_cons (a : K) (s : Multiset K) :
    differences (a ::ₘ s)=(-1)^s.card*((s.map (a-·)).prod)^2*differences s := by
  let F := fun x : K => (((a ::ₘ s).erase x).map (x-·)).prod
  let G := fun x : K => ((s.erase x).map (x-·)).prod
  have split : s.map F=s.map (fun x => (x-a)*G x) := by
    apply Multiset.map_congr rfl
    intro x hx
    simp [F,G,Multiset.erase_cons_tail_of_mem hx]
  have flip : (s.map (·-a)).prod=(-1)^s.card*(s.map (a-·)).prod := by
    have eq : s.map (·-a)=(s.map (a-·)).map Neg.neg := by simp [Multiset.map_map]
    rw [eq,Multiset.prod_map_neg,Multiset.card_map]
  change ((a ::ₘ s).map F).prod=_
  rw [Multiset.map_cons,Multiset.prod_cons,split,Multiset.prod_map_mul,flip]
  have head : F a=(s.map (a-·)).prod := by simp [F]
  rw [head];change _=_*_*((s.map G).prod);ring

theorem signed_differences_square (s : Multiset K) :
    IsSquare ((-1)^s.card.choose 2*differences s) := by
  induction s using Multiset.induction_on with
  | empty => simp [differences]
  | cons a s ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨(s.map (a-·)).prod*r,?_⟩
    rw [differences_cons,Multiset.card_cons,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]
    have one : ((-1:K)^s.card)^2=1 := by rw [pow_right_comm];norm_num
    linear_combination (s.map (a-·)).prod^2*hr+
      (-1:K)^(s.card.choose 2)*(s.map (a-·)).prod^2*differences s*one

theorem split_discr_square [CharZero K] {f : K[X]} (mon : f.Monic) (sp : f.Splits) : IsSquare f.discr := by
  by_cases low : f.natDegree=0
  · rw [eq_one_of_monic_natDegree_zero mon low,show (1:K[X])=C 1 by simp,discr_C]
    exact IsSquare.one
  have pos := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero low)
  have res := resultant_deriv (f:=f) pos
  rw [resultant_eq_prod_eval _ _ _ (by rw [natDegree_derivative]) sp,mon.leadingCoeff,
    one_pow,one_mul,mul_one] at res
  have evals : (f.roots.map f.derivative.eval).prod=differences f.roots := by
    unfold differences
    congr 1
    exact Multiset.map_congr rfl (fun x hx => sp.eval_root_derivative mon hx)
  rw [evals,←Nat.choose_two_right,sp.natDegree_eq_card_roots] at res
  have eq : f.discr=(-1)^f.roots.card.choose 2*differences f.roots := by
    rw [res]
    rcases neg_one_pow_eq_or K (f.roots.card.choose 2) with z|z <;> rw [z] <;> ring
  rw [eq]
  exact signed_differences_square _

#print axioms split_discr_square
end
end CunninghamChain.JonesDiscriminantRank
