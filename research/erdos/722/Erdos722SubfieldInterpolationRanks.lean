import Erdos722SubfieldDataInterpolation

/-! Relative extension counts become absolute prime-degree formulas for
any finite labelled assignment, including inconsistent assignments. -/
namespace Erdos722.CircleInterpolation
open Finset
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Finite K] [Finite L]

omit [Finite K] in
theorem relative_count {S : Finset K} {w : K → L} (f : generated S →+* L) (hf : respects S w f) :
    letI := f.toAlgebra
    Nat.card {g : K →+* L // realizesData S w g}=
      if Module.finrank (generated S) K∣Module.finrank (generated S) L then Module.finrank (generated S) K else 0 := by
  let := f.toAlgebra
  rw [Nat.card_congr (extensionAlgebraEquiv f hf)]
  by_cases fit : Module.finrank (generated S) K∣Module.finrank (generated S) L
  · rw [if_pos fit];exact FiniteField.natCard_algHom_of_finrank_dvd fit
  · rw [if_neg fit]
    have : IsEmpty (K →ₐ[generated S] L) :=
      ⟨fun g ↦ fit (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨g⟩)⟩
    exact Nat.card_of_isEmpty

theorem rank_from_orders {A M : Type*} [Field A] [Field M] [Finite M] [Algebra A M]
    {p e d : ℕ} (primeBase : 2≤p) (sa : Nat.card A=p^e) (sm : Nat.card M=p^d) :
    e*Module.finrank A M=d := by
  have eq := Module.natCard_eq_pow_finrank (K:=A) (V:=M)
  rw [sm,sa,←pow_mul] at eq
  exact Nat.pow_right_injective primeBase eq.symm

theorem assigned_count {S : Finset K} {w : K → L} (f : generated S →+* L) (hf : respects S w f)
    {p e d n : ℕ} (base : 2≤p) (ep : 0<e) (sg : Nat.card (generated S)=p^e)
    (sk : Nat.card K=p^d) (sl : Nat.card L=p^n) :
    Nat.card {g : K →+* L // realizesData S w g}=if d∣n then d/e else 0 := by
  let := f.toAlgebra
  have dk := rank_from_orders (A:=generated S) (M:=K) base sg sk
  have nl := rank_from_orders (A:=generated S) (M:=L) base sg sl
  rw [relative_count f hf,←dk,←nl]
  simp only [Nat.mul_dvd_mul_iff_left ep,Nat.mul_div_cancel_left _ ep]

theorem data_count (S : Finset K) (w : K → L) {p e d n : ℕ} (base : 2≤p) (ep : 0<e)
    (sg : Nat.card (generated S)=p^e) (sk : Nat.card K=p^d) (sl : Nat.card L=p^n) :
    Nat.card {g : K →+* L // realizesData S w g}=
      if d∣n ∧ ∃ f : generated S →+* L,respects S w f then d/e else 0 := by
  classical
  by_cases consistent : ∃ f : generated S →+* L,respects S w f
  · obtain ⟨f,hf⟩ := consistent
    rw [assigned_count f hf base ep sg sk sl]
    simp only [show (∃ f : generated S →+* L,respects S w f) from ⟨f,hf⟩,and_true]
  · have : IsEmpty {g : K →+* L // realizesData S w g} :=
      ⟨fun g ↦ consistent ⟨g.val.comp (generated S).subtype,g.property⟩⟩
    simp [consistent]

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.relative_count
#print axioms Erdos722.CircleInterpolation.rank_from_orders
#print axioms Erdos722.CircleInterpolation.assigned_count
#print axioms Erdos722.CircleInterpolation.data_count
