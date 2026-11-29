import Green33SquareOrderBinaryQuotients

/-! A finite abelian two-group without a cyclic quotient of order
2^(h+1) is killed by 2^h, by the finite abelian structure theorem. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect Green33TorsionDeficit
open scoped Classical DirectSum
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem binary_exponent (r h:ℕ) (size:Fintype.card G=2^r)
    (miss:¬∃ f:G→+ZMod (2^(h+1)),Function.Surjective f):
    ∀ x:G,2^h • x=0:=by
  obtain ⟨ι,_,p,hp,e,⟨g⟩⟩:=AddCommGroup.equiv_directSum_zmod_of_finite G
  let _ (i:ι):NeZero (p i^e i):=⟨pow_ne_zero _ (hp i).ne_zero⟩
  let f (i:ι):G→+ZMod (p i^e i):=(DFinsupp.evalAddMonoidHom i).comp g.toAddMonoidHom
  have onto (i:ι):Function.Surjective (f i):=by
    intro z;refine ⟨g.symm (DFinsupp.single i z),?_⟩
    change (g (g.symm _) i)=z
    rw [g.apply_symm_apply,DFinsupp.single_eq_same]
  have small (i:ι):p i^e i∣2^h:=by
    have count:=equal_fibers (f i) (onto i) 0
    rw [size,ZMod.card] at count
    obtain ⟨a,_,eq⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (show p i^e i∣2^r from ⟨_,count.symm⟩)
    rw [eq]
    apply pow_dvd_pow
    by_contra! large
    have dv:2^(h+1)∣p i^e i:=eq ▸ pow_dvd_pow _ large
    exact miss ⟨(ZMod.castHom dv (ZMod (2^(h+1)))).toAddMonoidHom.comp (f i),
      (ZMod.castHom_surjective dv).comp (onto i)⟩
  intro x
  apply g.injective
  rw [map_nsmul,map_zero]
  ext i
  obtain ⟨c,hc⟩:=small i
  change 2^h • (g x i)=0
  have zero: (p i^e i) • (g x i)=0:=by simpa only [ZMod.card] using (card_nsmul_eq_zero (x:=g x i))
  rw [hc,mul_nsmul,zero,nsmul_zero]

theorem four_kills_bound (bound:(twoTorsion G).card≤4) (ann:∀ x:G,4 • x=0):Fintype.card G≤16:=by
  let f:=doubling G
  have sub:univ.filter (fun z:G=>z∈f.range)⊆twoTorsion G:=by
    rintro z hz
    obtain ⟨x,rfl⟩:=show z∈f.range from (mem_filter.mp hz).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change x+x+(x+x)=0
    simpa only [show (4:ℕ)=2*2 from rfl,mul_nsmul,two_nsmul] using ann x
  have im:Nat.card f.range≤4:=by
    change Nat.card f.range≤4
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact (card_le_card sub).trans bound
  have ker:Nat.card f.ker=(twoTorsion G).card:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1;ext x;simp [twoTorsion,f,doubling,AddMonoidHom.mem_ker]
  have ct:=f.ker.card_mul_index
  rw [AddSubgroup.index_ker,ker,Nat.card_eq_fintype_card] at ct
  rw [←Nat.card_eq_fintype_card,←ct]
  simpa only [Nat.card_eq_fintype_card] using Nat.mul_le_mul bound im

#print axioms binary_exponent
#print axioms four_kills_bound
end
end Green33FiniteDefectOne
