import Green33DefectOneBinaryExponent

/-! If the binary rank is bounded, a sufficiently large dyadic divisor
forces a cyclic quotient. The bound uses the fibres of iterated doubling. -/
namespace Green33FiniteDefectOne
open Finset Green33SquareOrder Green33EvenOrderDefect Green33TorsionDeficit
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
theorem binary_fiber_bound (T:ℕ) (bound:(twoTorsion G).card≤T) (n:ℕ) (z:G):
    (univ.filter (fun x:G=>2^n • x=z)).card≤T^n:=by
  induction n generalizing z with
  | zero=>simp only [pow_zero,one_nsmul];exact card_le_one.mpr (fun x hx y hy=>(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  | succ n ih=>
    let J:=groupFiber (doubling G) z
    have small:J.card≤T:=by
      dsimp only [J];rw [doubling_fiber_count];split_ifs <;> omega
    let B (u:G):=univ.filter (fun x:G=>2^n • x=u)
    have cover:univ.filter (fun x:G=>2^(n+1) • x=z)⊆J.biUnion B:=by
      intro x hx
      have same:2 • (2^n • x)=z:=by simpa only [pow_succ,mul_nsmul] using (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨2^n • x,mem_filter.mpr ⟨mem_univ _,by simpa [doubling,two_nsmul] using same⟩,
        mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    calc _≤_:=card_le_card cover
         _≤_:=card_biUnion_le
         _≤∑ _u∈J,T^n:=sum_le_sum (fun u _=>ih u)
         _≤T^(n+1):=by
           simp only [sum_const,nsmul_eq_mul,pow_succ']
           exact Nat.mul_le_mul_right _ small

theorem dyadic_quotient (T r h:ℕ) (rank:(twoTorsion G).card≤T) (dv:2^r∣Fintype.card G)
    (large:T^h<2^r):∃ φ:G→+ZMod (2^(h+1)),Function.Surjective φ:=by
  obtain ⟨N,ct⟩:=quotient_of_size (2^r) G dv
  let Q:=G⧸N
  let _ : Fintype Q:=Fintype.ofFinite Q
  let π:G→+Q:=QuotientAddGroup.mk' N
  have onto:Function.Surjective π:=QuotientAddGroup.mk'_surjective N
  have size:Fintype.card Q=2^r:=by rw [←Nat.card_eq_fintype_card];exact ct
  by_contra miss
  have no:¬∃ f:Q→+ZMod (2^(h+1)),Function.Surjective f:=by
    rintro ⟨f,hf⟩;exact miss ⟨f.comp π,hf.comp onto⟩
  have ann:=binary_exponent r h size no
  have b:=binary_fiber_bound T ((quotient_torsion π onto).trans rank) h (0:Q)
  simp [ann,size] at b
  omega

#print axioms dyadic_quotient
end Green33FiniteDefectOne
