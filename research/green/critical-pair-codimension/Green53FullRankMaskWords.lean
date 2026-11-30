import Green53SpanningMaskPadding
import Green53IndependentArrayTests

/-! # Lower mass of closed spanning words in a half alphabet -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [Fintype W] [AddCommGroup W] [Module F W]

theorem padded_count {m n : ℕ} (room : m+m≤n) (S : Finset W) (zero : (0:W)∈S) (g : Fin m→W)
    (inside : ∀ i,g i∈S) (onto : Function.Surjective (combine g)) :
    S.card^(n-(m+m))≤(univ.filter (closed_mask (n:=n) S)).card := by
  classical
  obtain ⟨l,rfl⟩ : ∃ l,n=(m+l)+m := ⟨n-(m+m),by omega⟩
  let f (x : Fin l→S) := (spanning_pad S zero g inside onto (fun j => (x j).val) (fun j => (x j).property)).choose
  have spec (x : Fin l→S) := (spanning_pad S zero g inside onto (fun j => (x j).val) (fun j => (x j).property)).choose_spec
  let p (x : Fin l→S) : univ.filter (closed_mask (n:=(m+l)+m) S) := ⟨f x,mem_filter.mpr ⟨mem_univ _,(spec x).1⟩⟩
  have inj : Function.Injective p := by
    intro a b eqn
    funext j
    apply Subtype.ext
    exact ((spec a).2 j).symm.trans ((congrFun (congrArg Subtype.val eqn) _).trans ((spec b).2 j))
  simpa only [Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,Fintype.card_coe,show (m+l+m)-(m+m)=l by omega] using Fintype.card_le_of_injective p inj

theorem padded_mass {m n : ℕ} (room : m+m≤n) (S : Finset W) (half : 2*S.card=Fintype.card W)
    (zero : (0:W)∈S) (g : Fin m→W) (inside : ∀ i,g i∈S) (onto : Function.Surjective (combine g)) :
    (1/(S.card:ℝ))^(m+m)*(1/2:ℝ)^n ≤ mass (closed_mask (n:=n) S) := by
  have pos : 0<(S.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨0,zero⟩
  have h := (Nat.cast_le (α:=ℝ)).mpr (padded_count room S zero g inside onto)
  rw [Nat.cast_pow] at h
  rw [mass_finset _ (univ.filter (closed_mask (n:=n) S)) (by simp)]
  simp only [Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  apply (le_div_iff₀ (by positivity : 0<(Fintype.card W:ℝ)^n)).mpr
  apply le_trans _ h
  have card : (Fintype.card W:ℝ)=2*(S.card:ℝ) := by exact_mod_cast half.symm
  have exp : (S.card:ℝ)^(m+m)*(S.card:ℝ)^(n-(m+m))=S.card^n := by rw [←pow_add,Nat.add_sub_of_le room]
  rw [card,mul_pow,div_pow,div_pow,one_pow,one_pow]
  field_simp
  nlinarith only [exp]

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.padded_count
#print axioms Green53CriticalPairCodimension.padded_mass
