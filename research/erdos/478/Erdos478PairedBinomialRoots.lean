import Erdos478EvenOrbitDeficit

/-! The roots of X^(2r)-1 form r opposite pairs. They fit the same
reflected factor slots used for a factorial gap of length 2r. -/
namespace Erdos478.PeriodWitness
open Polynomial Finset EffectiveResolvent
open scoped Polynomial Classical
noncomputable section

def pairedIndex (r : ℕ) : Fin r × Bool ≃ Fin (2*r) := by
  let f (p : Fin r × Bool) : Fin (2*r) := ⟨if p.2 then r+p.1.val else p.1.val,by
    split <;> omega⟩
  have inj : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have hh := congrArg Fin.val eq
    cases x <;> cases y <;> simp [f] at hh ⊢ <;> omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [mul_comm]⟩)

theorem paired_unity (r : ℕ) (hr : 0 < r) :
    ∃ a : Fin (2*r) ↪ ℂ, ∃ v : Fin r × Bool ≃ Fin (2*r),
      (X^(2*r)-C 1 : ℂ[X])=∏ j,(X-C (a j)) ∧
      (∀ j,a (v (j,true))=(0:ℂ)-a (v (j,false))) ∧ ∀ j,‖a j‖=1 := by
  classical
  let n := 2*r
  let F : ℂ[X] := X^n-C 1
  have hn : n≠0 := by dsimp [n];omega
  let ζ := Complex.exp (2*Real.pi*Complex.I/(n:ℂ))
  have primitive : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have halfway : ζ^r= -1 := (sq_eq_one_iff.mp (show (ζ^r)^2=1 by
    rw [←pow_mul,mul_comm];exact primitive.pow_eq_one)).resolve_left
      (primitive.pow_ne_one_of_pos_of_lt hr.ne' (by dsimp [n];omega))
  have sep : F.Separable := separable_X_pow_sub_C 1 (by exact_mod_cast hn) one_ne_zero
  obtain ⟨a,factors⟩ := enumerate_roots F (monic_X_pow_sub_C _ hn) (IsAlgClosed.splits _) sep natDegree_X_pow_sub_C
  have root (x : ℂ) : F.IsRoot x ↔ ∃ i,a i=x := by
    rw [factors,IsRoot.def,eval_prod,Finset.prod_eq_zero_iff]
    simp only [mem_univ,true_and,eval_sub,eval_X,eval_C,sub_eq_zero]
    exact exists_congr (fun i ↦ eq_comm)
  have get (j : Fin n) : ∃ i,a i=ζ^j.val := by
    apply (root _).mp
    change F.eval _=0
    simp only [F,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    rw [←pow_mul,mul_comm,pow_mul,primitive.pow_eq_one,one_pow]
  choose f hf using get
  have fi : Function.Injective f := by
    intro i j ij
    exact Fin.ext (primitive.pow_inj i.isLt j.isLt ((hf i).symm.trans ((congrArg a ij).trans (hf j))))
  let perm := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,by simp [n]⟩)
  let v := (pairedIndex r).trans perm
  refine ⟨a,v,factors,?_,?_⟩
  · intro j
    change a (f (pairedIndex r (j,true)))=0-a (f (pairedIndex r (j,false)))
    rw [hf,hf]
    change ζ^(r+j.val)=0-ζ^j.val
    rw [pow_add,halfway]
    ring
  · intro j
    obtain ⟨x,hx⟩ := perm.surjective j
    change f x=j at hx
    rw [←hx,hf,norm_pow,primitive.norm'_eq_one hn,one_pow]

#print axioms pairedIndex
#print axioms paired_unity
end
end Erdos478.PeriodWitness
