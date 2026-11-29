import Green33SquareOrderProjectedSpike
import Green33SquareOrderPrimeQuotients

/-! Every odd quotient whose order divides the square of an integer root
selects that same root. The induction removes one subgroup of prime order. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect
open scoped Classical

theorem hall_spike (k h:ℤ) (root:h^2+h=k) (N:ℕ):
    ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G], Fintype.card G=N →
    Odd N → (N:ℤ)∣h^2 → ∀ (A:Mask G) (L:ℤ), (∑ z:G,A.coeff z)=k →
    A^2+push (doubling G) A=(k:Mask G)+(L:Mask G)*whole G →
    ∃ C:ℤ,A=(h:Mask G)+(C:Mask G)*whole G ∧ (N:ℤ)*C=h^2:=by
  induction N using Nat.strong_induction_on with
  | h N ih=>
    intro G _ _ _ card odd dv A L mass law
    have pos:0<N:=card ▸ Fintype.card_pos
    by_cases one:N=1
    · let _ : Subsingleton G:=Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have onlyZero:(∑ z:G,A.coeff z)=A.coeff 0:=sum_eq_single 0
        (fun x _ ne=>False.elim (ne (Subsingleton.elim x 0))) (fun absent=>False.elim (absent (mem_univ 0)))
      have just:A.coeff 0=k:=onlyZero.symm.trans mass
      refine ⟨h^2,?_,by simp [one]⟩
      ext z;rw [Subsingleton.elim z 0,just]
      simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,scalar_coeff,whole,vector_coeff,mul_one]
      simp [AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,←root,add_comm]
    obtain ⟨p,prime,pN⟩:=Nat.exists_prime_and_dvd one
    let _ : Fact p.Prime:=⟨prime⟩
    obtain ⟨S,sCard,ann⟩:=prime_kernel (G:=G) p (card ▸ pN)
    let B:=G⧸S
    let _ : Fintype B:=Fintype.ofFinite B
    let π:=QuotientAddGroup.mk' S
    have onto:Function.Surjective π:=QuotientAddGroup.mk'_surjective S
    have ct:N=Fintype.card B*p:=by
      have hh:=AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
      rw [sCard,Nat.card_eq_fintype_card,card,Nat.card_eq_fintype_card] at hh;exact hh
    have bp:=Fintype.card_pos (α:=B)
    have less:Fintype.card B<N:=by rw [ct];simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left prime.one_lt bp
    have prod: (N:ℤ)=(Fintype.card B:ℤ)*p:=by exact_mod_cast ct
    obtain ⟨u,hu⟩:=dv
    have divB:(Fintype.card B:ℤ)∣h^2:=⟨p*u,by rw [hu,prod];ring⟩
    have oddB:Odd (Fintype.card B):=by rw [ct,Nat.odd_mul] at odd;exact odd.1
    obtain ⟨C,form,eqC⟩:=ih (Fintype.card B) less B rfl oddB divB (push π A) _
      ((push_mass π A).trans mass) (push_law π onto A k L law)
    have ch:C=(p:ℤ)*u:=by
      apply mul_left_cancel₀ (show (Fintype.card B:ℤ)≠0 by exact_mod_cast bp.ne')
      rw [eqC,hu,prod];ring
    have ph:(p:ℤ)∣h:=by
      apply (Nat.prime_iff_prime_int.mp prime).dvd_of_dvd_pow (n:=2)
      exact ⟨(Fintype.card B:ℤ)*u,by rw [hu,prod];ring⟩
    have pk:(p:ℤ)∣k:=root ▸ dvd_add (ph.trans (dvd_pow_self _ (by decide:2≠0))) ph
    have same (x y:G) (xy:π x=π y):p^1 • x=p^1 • y:=by
      have mem:x-y∈S:=by
        have d:π (x-y)=0:=by rw [map_sub,xy,sub_self]
        change QuotientAddGroup.mk (x-y)=(0:B) at d
        simpa only [QuotientAddGroup.eq_zero_iff] using d
      have a:=ann (x-y) mem
      simpa only [pow_one] using (sub_eq_zero.mp (by simpa only [nsmul_sub] using a))
    have cnt (v:B):(p:ℤ)∣∑ x∈univ.filter (fun t=>π t=v),A.coeff x:=by
      rw [←push_coeff,form]
      simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,scalar_coeff,whole,vector_coeff,mul_one]
      simp only [AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Int.cast_id]
      apply dvd_add _ ⟨u,ch⟩
      split_ifs <;> simp_all
    obtain ⟨x,y,ne⟩:=Fintype.one_lt_card_iff.mp (show 1<Fintype.card G by omega)
    obtain ⟨v,nz⟩:∃ v:G,v≠0:=by by_cases hx:x=0;exact ⟨y,fun hy=>ne (hx.trans hy.symm)⟩;exact ⟨x,hx⟩
    obtain ⟨a,F,shape,ar,pa⟩:=projected_spike A k L p 1 π (card ▸ odd) law pk same cnt v nz
    have split:(a-h)*(a+h+1)=0:=by nlinarith only [root,ar]
    have lock:a=h:=by
      rcases mul_eq_zero.mp split with e|e
      · linarith
      have pd: (p:ℤ)∣(1:ℤ):=by rw [show (1:ℤ)= -(a+h) by omega,dvd_neg];exact dvd_add pa ph
      have bad:p∣1:=by exact_mod_cast pd
      exact (prime.not_dvd_one bad).elim
    rw [lock] at shape
    refine ⟨F,shape,?_⟩
    rw [shape,total_spike] at mass
    rw [←card];linarith only [mass,root]

#print axioms hall_spike
end
end Green33SquareOrder
