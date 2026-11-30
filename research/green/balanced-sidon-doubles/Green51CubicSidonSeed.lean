import Green51SidonForcedLabels
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.ReduceModChar

/-! # Sidon seeds from the binary cubic graph -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51SidonThinning
open scoped Classical
local notation "F" => ZMod 2

theorem cubic_unique {K : Type*} [Field K] [CharP K 2] {a b c d : K} (ne : a≠b)
    (s : a+b=c+d) (cube : a^3+b^3=c^3+d^3) : a=c ∨ a=d := by
  have expand (x y : K) : (x+y)^3=x^3+y^3+x*y*(x+y) := by
    ring_nf
    reduce_mod_char!
  have nz : a+b≠0 := fun h => ne (add_right_cancel (h.trans (CharTwo.add_self_eq_zero b).symm))
  have identical : (a+b)^3=(c+d)^3 := congrArg (fun x : K => x^3) s
  rw [expand,expand,←s,←cube] at identical
  have prod : a*b=c*d := mul_right_cancel₀ nz (add_left_cancel identical)
  have eq : (a-c)*(a-d)=0 := by linear_combination a*s-prod
  rcases mul_eq_zero.mp eq with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

theorem full_cubic_seed {m : ℕ} (hm : 0< m) :
    ∃ S : Finset (Cube (2*m)),S.card=2^m ∧ unique_pairs S := by
  classical
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have dim : finrank F K=m := GaloisField.finrank 2 hm.ne'
  let E : (K×K) ≃ₗ[F] Cube (2*m) := LinearEquiv.ofFinrankEq _ _ (by simp [Cube,Module.finrank_prod,dim,two_mul])
  let f (x : K) := E (x,x^3)
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst (E.injective h)
  let S := univ.image f
  refine ⟨S,?_,?_⟩
  · rw [show S.card=Fintype.card K by simp [S,card_image_of_injective _ inj],←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm.ne'
  · intro a ha b hb c hc d hd ne eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    obtain ⟨c,_,rfl⟩ := mem_image.mp hc
    obtain ⟨d,_,rfl⟩ := mem_image.mp hd
    change E (a,a^3)+E (b,b^3)=E (c,c^3)+E (d,d^3) at eq
    rw [←map_add,←map_add] at eq
    have pair := E.injective eq
    rcases cubic_unique (fun h => ne (congrArg f h)) (congrArg Prod.fst pair) (congrArg Prod.snd pair) with h|h
    · exact Or.inl (congrArg f h)
    · exact Or.inr (congrArg f h)

end Green51SidonThinning

#print axioms Green51SidonThinning.cubic_unique
#print axioms Green51SidonThinning.full_cubic_seed
