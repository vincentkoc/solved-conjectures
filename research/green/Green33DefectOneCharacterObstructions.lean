import Green33DefectOneSmallCharacters
import Green33DefectOneCenteredMasks
import Green33DefectOneParityLayers

/-! Character obstructions apply to the actual projected label mask:
every safe cyclic quotient of order eight is impossible, and quotients
of orders three, four, and five impose explicit integer equations. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect Green33TorsionDeficit Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem push_symmetric (φ:G→+K) (A:Mask G) (sym:∀ x,A.coeff (-x)=A.coeff x) (z:K):
    (push φ A).coeff (-z)=(push φ A).coeff z:=by
  rw [push_coeff,push_coeff,sum_filter,sum_filter]
  apply Fintype.sum_equiv (Equiv.neg G)
  intro x
  simp only [Equiv.neg_apply,map_neg,sym,neg_eq_iff_eq_neg]

structure CharacterProfile (K:Type) [AddCommGroup K] [Fintype K] (k:ℕ) where
  mask:Mask K
  baseline:ℤ
  mass:total mask=k
  symmetric:∀ z,mask.coeff (-z)=mask.coeff z
  law:mask^2+push (doubling K) mask=(((k:ℤ)+1:ℤ):Mask K)+(baseline:Mask K)*whole K

theorem character_profile (D:Finset G) (stable:reflectedPart D 0=D) (full:D+D=univ)
    (odd:D.card%2=1) (size:D.card^2=2*Fintype.card G+1) (φ:G→+K) (onto:Function.Surjective φ)
    (kill:(twoTorsion G).card=4 ∨ ∀ x:G,x+x=0 → φ x=0):Nonempty (CharacterProfile K D.card):=by
  refine ⟨⟨push φ (labels D),_,(push_mass _ _).trans (label_total D),push_symmetric φ _ ?_,
    centered_projection D stable full odd size φ onto kill⟩⟩
  intro x
  have neg:-x∈D ↔ x∈D:=by simpa only [stable,zero_sub] using reflect_mem_iff D 0 x
  simp only [labels_coeff,neg]

theorem octic_exclusion (k:ℕ) (large:7≤k) (odd:k%2=1) (P:CharacterProfile (ZMod 8) k):False:=by
  obtain ⟨u,v,a,b,h2,h4,h8,ab⟩:=octic_readout P.mask _ _ _ P.symmetric P.mass P.law
  apply octic_impossible k u v a b (by exact_mod_cast large) (by linarith only [h2]) h4 h8 ab
  obtain ⟨j,hj⟩:=Nat.odd_iff.mpr odd
  exact ⟨j,by exact_mod_cast hj⟩

theorem quartic_square (k:ℕ) (P:CharacterProfile (ZMod 4) k):∃ v:ℤ,v^2=k ∨ v^2=(k:ℤ)+2:=by
  obtain ⟨u,v,h2,h4⟩:=cyclic4_readout P.mask _ _ _ P.symmetric P.mass P.law
  have hu:(u-1)*(u+1)=0:=by nlinarith only [h2]
  refine ⟨v,?_⟩
  rcases mul_eq_zero.mp hu with e|e
  · exact Or.inl (by linarith only [h4,e])
  exact Or.inr (by linarith only [h4,e])

private theorem no_small_root (h C:ℤ) (lo:6<C) (hi:C<12) (eq:h^2+h=C):False:=by
  by_cases neg:h≤ -4
  · nlinarith only [eq,hi,mul_nonneg (show 0≤ -h-4 by omega) (show 0≤ -h+3 by omega)]
  by_cases pos:3≤h
  · nlinarith only [eq,hi,mul_nonneg (show 0≤h-3 by omega) (show 0≤h+4 by omega)]
  interval_cases h <;> omega

theorem ternary_seven (P:CharacterProfile (ZMod 3) 7):False:=by
  obtain ⟨h,eq⟩:=cyclic3_readout P.mask _ _ P.symmetric P.law
  exact no_small_root h 8 (by decide) (by decide) (by simpa using eq)

theorem quintic_nine (P:CharacterProfile (ZMod 5) 9):False:=by
  obtain ⟨h,eq⟩:=cyclic5_readout P.mask _ _ _ P.symmetric P.mass P.law (by decide)
  exact no_small_root h 10 (by decide) (by decide) (by simpa using eq)

#print axioms character_profile
#print axioms octic_exclusion
#print axioms quartic_square
#print axioms ternary_seven
#print axioms quintic_nine
end
end Green33FiniteDefectOne
