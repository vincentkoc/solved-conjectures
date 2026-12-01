import Green51QuarticOmissionInjection
import Green51QuarticDegenerateRows

/-! # Finite omission estimates for arbitrary quartic sheets -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable {I : Type*} [Fintype I]

theorem genuine_omissions (d u b a z : I → K) (non : ∀ i,u i≠0) (odd : Algebra.trace F K 1=1)
    {B : ℤ} (nn : 0≤B) (lb : ∀ f : K×K,f≠0 → -B≤kloosterman f) :
    (Fintype.card Kˣ : ℤ)*(Fintype.card K : ℤ) ≤ (2:ℤ)^(Fintype.card I)*
      (((missed (fun i => quartic (d i) (u i) (b i) (a i) (z i))).card : ℤ)+(Fintype.card K : ℤ)*B) := by
  classical
  letI : Finite (Module.Dual F (I → F)) :=
    Finite.of_injective (fun l : Module.Dual F (I → F) => (l : (I → F) → F)) DFunLike.coe_injective
  letI : Fintype (Module.Dual F (I → F)) := Fintype.ofFinite _
  have det := simultaneous_lower (leftMap u b a) (rightMap u b a) (reciprocalMap u d) nn lb
  have size : Fintype.card (Module.Dual F (I → F)) = 2^Fintype.card I := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    simp
  rw [size,Nat.cast_pow,Nat.cast_ofNat] at det
  apply det.trans
  gcongr
  exact_mod_cast zeros_missed d u b a z non odd

theorem quartic_omissions (d u b a z : I → K) (odd : Algebra.trace F K 1=1)
    {B : ℤ} (nn : 0≤B) (lb : ∀ f : K×K,f≠0 → -B≤kloosterman f) :
    (Fintype.card Kˣ : ℤ)*(Fintype.card K : ℤ) ≤ (2:ℤ)^(Fintype.card I)*
      (((missed (fun i => quartic (d i) (u i) (b i) (a i) (z i))).card : ℤ)+
       (Fintype.card I : ℤ)*(Fintype.card Kˣ : ℤ)+(Fintype.card K : ℤ)*B) := by
  classical
  let P := {i : I // u i≠0}
  have det := genuine_omissions (fun i : P => d i.val) (fun i => u i.val)
    (fun i => b i.val) (fun i => a i.val) (fun i => z i.val) (fun i => i.property) odd nn lb
  have count := split_degenerate d u b a z
  have sub : Fintype.card P ≤ Fintype.card I := Fintype.card_le_of_injective _ Subtype.val_injective
  have rest : Fintype.card I-Fintype.card P ≤ Fintype.card I := Nat.sub_le ..
  have cap : (missed (fun i : P => quartic (d i.val) (u i.val) (b i.val) (a i.val) (z i.val))).card ≤
      (missed (fun i : I => quartic (d i) (u i) (b i) (a i) (z i))).card+Fintype.card I*Fintype.card Kˣ := by
    rw [Fintype.card_units]
    exact count.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rest) _)
  apply det.trans
  apply mul_le_mul (pow_le_pow_right₀ (by decide : 1≤(2:ℤ)) sub) _ (by positivity) (by positivity)
  have cap' : ((missed (fun i : P => quartic (d i.val) (u i.val) (b i.val) (a i.val) (z i.val))).card : ℤ) ≤
      ((missed (fun i : I => quartic (d i) (u i) (b i) (a i) (z i))).card:ℤ)+(Fintype.card I:ℤ)*(Fintype.card Kˣ:ℤ) := by exact_mod_cast cap
  linarith only [cap']

theorem fourth_lower {B : ℤ} (nn : 0≤B) (bound : 3*(Fintype.card K : ℤ)^3 ≤ B^4)
    (f : K×K) (hf : f≠0) : -B≤kloosterman f := by
  have fourth := (pointwise_fourth hf).trans bound
  by_contra! below
  have strict : B^4<(-kloosterman f)^4 := pow_lt_pow_left₀ (by omega) nn (by decide)
  nlinarith only [fourth,strict]

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.genuine_omissions
#print axioms Green51QuarticGraphs.quartic_omissions
#print axioms Green51QuarticGraphs.fourth_lower
