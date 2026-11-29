import Green33BinaryRainbowSpread
import Green33SyndromeBits

/-! Additive transport between binary vector spaces of equal cardinality. -/

open Finset

namespace Green33BinaryDirections

theorem elementary_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (twoA : ∀ a : A,a+a=0) (twoB : ∀ b : B,b+b=0)
    (same : Fintype.card A=Fintype.card B) : Nonempty (A ≃+ B) := by
  let _ : Module (ZMod 2) A := AddCommGroup.zmodModule (fun a => by simpa [two_nsmul] using twoA a)
  let _ : Module (ZMod 2) B := AddCommGroup.zmodModule (fun b => by simpa [two_nsmul] using twoB b)
  rw [Module.card_eq_pow_finrank (K:=ZMod 2) (V:=A),
    Module.card_eq_pow_finrank (K:=ZMod 2) (V:=B),ZMod.card] at same
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (Nat.pow_right_injective (by decide : 2≤2) same)
  exact ⟨e.toAddEquiv⟩

theorem transport_rainbow {A B I : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A≃+B) {S : Finset A} {f : A→I} (h : Rainbow S f) :
    Rainbow (S.map e.toEmbedding) (f ∘ e.symm) := by
  intro z nz
  obtain ⟨a,ha,b,hb,ne,rep⟩ := h (e.symm z) (by simpa using nz)
  refine ⟨e a,mem_map.mpr ⟨a,ha,rfl⟩,e b,mem_map.mpr ⟨b,hb,rfl⟩,?_,?_⟩
  · simpa using ne
  · rw [←map_add,rep,e.apply_symm_apply]

theorem rainbow_cover {A I : Type*} [AddCommGroup A] {S : Finset A} {f : A→I}
    (h : Rainbow S f) : CoversNonzero S := by
  intro z nz
  obtain ⟨a,ha,b,hb,ne,rep⟩ := h z nz
  exact ⟨a,ha,b,hb,fun e => ne (congrArg f e),rep⟩

theorem cube_two {n : ℕ} (a : Cube n) : a+a=0 := by ext i;exact CharTwo.add_self_eq_zero _

theorem cube_card (n : ℕ) : Fintype.card (Cube n)=2^n := by simp [Cube,Fintype.card_pi,ZMod.card]

end Green33BinaryDirections

#print axioms Green33BinaryDirections.elementary_equiv
#print axioms Green33BinaryDirections.transport_rainbow
#print axioms Green33BinaryDirections.rainbow_cover
