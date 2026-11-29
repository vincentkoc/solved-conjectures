import Green33SquareOrderHallSpike

/-! A nontrivial prime-order quotient produces consecutive integer factors
of the positive budget. A quotient dividing either factor squared bounds that factor. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem prime_root (A:Mask G) (k L:ℤ) (p:ℕ) [Fact p.Prime] (odd:Odd p)
    (card:Fintype.card G=p) (pk:(p:ℤ)∣k) (mass:(∑ x:G,A.coeff x)=k)
    (law:A^2+push (doubling G) A=(k:Mask G)+(L:Mask G)*whole G):
    ∃ a:ℤ,a^2+a=k:=by
  let φ:G→Unit:=fun _=>()
  have same (x y:G) (_:φ x=φ y):p^1 • x=p^1 • y:=by
    rw [pow_one,←card,card_nsmul_eq_zero,card_nsmul_eq_zero]
  have cnt (v:Unit):(p:ℤ)∣∑ x∈univ.filter (fun t=>φ t=v),A.coeff x:=by simpa [φ,mass] using pk
  have big:1<Fintype.card G:=card ▸ (Fact.out:p.Prime).one_lt
  obtain ⟨x,y,ne⟩:=Fintype.one_lt_card_iff.mp big
  obtain ⟨v,nz⟩:∃ v:G,v≠0:=by by_cases hx:x=0;exact ⟨y,fun hy=>ne (hx.trans hy.symm)⟩;exact ⟨x,hx⟩
  obtain ⟨a,_,_,r,_⟩:=projected_spike A k L p 1 φ (card ▸ odd) law pk same cnt v nz
  exact ⟨a,r⟩

theorem root_mass_bound (A:Mask G) (k h L:ℤ) (root:h^2+h=k)
    (odd:Odd (Fintype.card G)) (dvd:(Fintype.card G:ℤ)∣h^2)
    (nonnegative:0≤A.coeff 0) (mass:(∑ x:G,A.coeff x)=k)
    (eq:A^2+push (doubling G) A=(k:Mask G)+(L:Mask G)*whole G):
    0≤(Fintype.card G:ℤ)*h+h^2:=by
  obtain ⟨C,form,ct⟩:=hall_spike k h root _ G rfl odd dvd A L mass eq
  rw [form] at nonnegative
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,scalar_coeff,whole,vector_coeff,mul_one] at nonnegative
  simp only [AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_true,
    Int.cast_id] at nonnegative
  have b:=mul_nonneg (Int.natCast_nonneg (Fintype.card G)) nonnegative
  nlinarith only [b,ct]

#print axioms prime_root
#print axioms root_mass_bound
end
end Green33SquareOrder
