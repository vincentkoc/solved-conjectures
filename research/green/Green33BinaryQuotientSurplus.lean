import Green33LatticeTorsionSurplus

/-! Every elementary binary quotient has order dividing the size of
the kernel of doubling. Independent parity checks therefore consume
covering surplus exponentially in their number. -/
namespace Green33TorsionDeficit
open Finset Green33AbelianDefect
open scoped Classical

theorem binary_quotient_dvd {G K:Type*} [AddCommGroup G] [Finite G] [AddCommGroup K] [Finite K]
    (φ:G→+K) (onto:Function.Surjective φ) (binary:∀ x:K,x+x=0) :
    Nat.card K∣Nat.card {x:G // x+x=0} := by
  let f:G→+G:=AddMonoidHom.id G+AddMonoidHom.id G
  have sub:f.range≤φ.ker:=by
    rintro _ ⟨x,rfl⟩
    change φ (x+x)=0
    rw [map_add,binary]
  have eq:f.range.index=Nat.card f.ker:=by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=f.range))
    rw [f.range.card_mul_index,mul_comm,←AddSubgroup.index_ker f,f.ker.card_mul_index]
  have dv:=AddSubgroup.index_dvd_of_le sub
  rw [eq,AddSubgroup.index_ker,φ.range_eq_top_of_surjective onto,AddSubgroup.card_top] at dv
  exact dv

theorem lattice_parity_checks {n t r:ℕ} (L:AddSubgroup (Fin n→ℤ)) [Finite ((Fin n→ℤ) ⧸ L)]
    (cover:∀ x:Fin n→ℤ,∃ y∈L,leeWeight (x-y)≤2) (volume:2*n^2+2*n+1≤L.index+t)
    (P:(Fin n→ℤ)→+(Fin r→ZMod 2)) (onto:Function.Surjective P) (checks:L≤P.ker) :
    2^r≤t+1 := by
  let φ:=QuotientAddGroup.lift L P checks
  have surj:Function.Surjective φ:=fun a=>by
    obtain ⟨x,rfl⟩:=onto a
    exact ⟨QuotientAddGroup.mk' L x,rfl⟩
  have div:=binary_quotient_dvd φ surj (fun x=>by ext i;change x i+x i=0;rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul])
  have ne:Nonempty {x:(Fin n→ℤ) ⧸ L // x+x=0}:=⟨0,zero_add _⟩
  have bound:=Nat.le_of_dvd (Nat.card_pos (α:={x:(Fin n→ℤ) ⧸ L // x+x=0})) div
  apply le_trans _ (lattice_torsion_surplus L cover volume)
  simpa [Nat.card_eq_fintype_card,Fintype.card_pi] using bound

#print axioms binary_quotient_dvd
#print axioms lattice_parity_checks
end Green33TorsionDeficit
