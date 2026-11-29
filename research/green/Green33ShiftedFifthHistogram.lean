import Green33FifthMomentCosts
import Green33DilatedAtomPairs

/-! Summing the pointwise fifth-power constraint needs just one-site
frequencies and the pair frequency at the difference of the exceptional sites. -/
namespace Green33FifthDeficit
open Finset Green33DilatedProfile
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G]

private theorem count_bits (p:G→Prop) [DecidablePred p] :
    (∑ z,bit (p z))=((univ.filter p).card:ℝ):=by
  dsimp only [bit];rw [←sum_filter];simp

private theorem translate (u:G→ℝ) (v:G):(∑ z,u (z+v))=∑ z,u z:=
  Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _=>rfl)

theorem aggregate_cost (f g:G→ℕ) (s:G) (r:ℕ) (low:r≤1) :
    let Q:ℝ:=Fintype.card G
    let N:ℝ:=(univ.filter (fun z=>f z=r+3)).card
    let P:ℝ:=upperPairs f r (s+s)
    let off:ℝ:=(univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card
    let err:ℝ:=(univ.filter (fun z=>g z%5≠(3+f (z-s)+f (z+s))%5)).card
    (if r=0 then 3*Q-4*N+5*P else -12*N+8*P) ≤
      (∑ z,charge r (g z))+6*(2*off+err) := by
  let u (z:G):=bit (f z=r+3)
  let o (z:G):=bit (f z≠r ∧ f z≠r+3)
  let e (z:G):=bit (g z%5≠(3+f (z-s)+f (z+s))%5)
  have prod:(∑ z,u z*u (z+(s+s)))=(upperPairs f r (s+s):ℝ):=by
    unfold upperPairs;rw [←count_bits]
    apply sum_congr rfl;intro z _
    dsimp [u,bit];split_ifs <;> simp_all
  have pt (z:G):model r (u z) (u (z+(s+s)))≤charge r (g (z+s))+
      6*(o z+o (z+(s+s))+e (z+s)):=by
    simpa only [u,o,e,add_sub_cancel_right,add_assoc] using
      point_cost r (g (z+s)) (f z) (f (z+(s+s))) low
  have total:=sum_le_sum (s:=univ) (fun z _=>pt z)
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,sum_add_distrib,translate o,translate e,
    translate (fun z=>charge r (g z)) s] at total
  have om: (∑ z,o z)=((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ):=count_bits _
  have em: (∑ z,e z)=((univ.filter (fun z=>g z%5≠(3+f (z-s)+f (z+s))%5)).card:ℝ):=count_bits _
  have um: (∑ z,u z)=((univ.filter (fun z=>f z=r+3)).card:ℝ):=count_bits _
  dsimp only
  rw [om,em] at total
  by_cases zero:r=0
  · simp only [model,if_pos zero,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum,
      sum_const,card_univ,nsmul_eq_mul,translate u,um,prod] at total
    rw [if_pos zero];linarith only [total]
  · simp only [model,if_neg zero,mul_assoc,sum_add_distrib,←mul_sum,translate u,um,prod] at total
    rw [if_neg zero];linarith only [total]

#print axioms aggregate_cost
end Green33FifthDeficit
