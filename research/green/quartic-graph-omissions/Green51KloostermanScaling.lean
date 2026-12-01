import Green51ReciprocalFourthMoment

/-! # Uniform estimates from multiplicative scaling -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def scaled (f : K×K) (u : Kˣ) : K×K := (f.1*(u:K),f.2*(u:K)⁻¹)

theorem scale_invariant (f : K×K) (u : Kˣ) : kloosterman (scaled f u)=kloosterman f := by
  classical
  have he (x : Kˣ) : charPair (scaled f u) (point x)=charPair f (point (u*x)) := by
    simp only [charPair,point,scaled,Units.val_mul,mul_inv_rev]
    congr 1
    ring
  unfold kloosterman
  simp_rw [he]
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun x : Kˣ => charPair f (point x))

theorem scaled_injective {f : K×K} (hf : f≠0) : Function.Injective (scaled f) := by
  intro u v h
  by_cases ha : f.1=0
  · have hb : f.2≠0 := fun h => hf (Prod.ext ha h)
    exact Units.ext (inv_injective (mul_left_cancel₀ hb (congrArg Prod.snd h)))
  · exact Units.ext (mul_left_cancel₀ ha (congrArg Prod.fst h))

theorem pointwise_fourth {f : K×K} (hf : f≠0) :
    (kloosterman f)^4 ≤ 3*(Fintype.card K : ℤ)^3 := by
  classical
  let s := (univ : Finset Kˣ).image (scaled f)
  have sub : (∑ g ∈ s,(kloosterman g)^4) ≤ ∑ g : K×K,(kloosterman g)^4 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => by positivity)
  have orbit : (∑ g ∈ s,(kloosterman g)^4)=(Fintype.card Kˣ : ℤ)*(kloosterman f)^4 := by
    change (∑ g ∈ univ.image (scaled f),(kloosterman g)^4)=_
    rw [sum_image (fun x _ y _ h => scaled_injective hf h)]
    simp [scale_invariant]
  rw [orbit] at sub
  have h := sub.trans (fourth_moment (K := K))
  have hu : 0 < (Fintype.card Kˣ : ℤ) := by exact_mod_cast Fintype.card_pos
  have hn : (Fintype.card Kˣ : ℤ) ≤ Fintype.card K := by
    exact_mod_cast (card_units_lt K).le
  have hb : (kloosterman f)^4 ≤ (3*(Fintype.card K : ℤ)^2)*(Fintype.card Kˣ : ℤ) :=
    le_of_mul_le_mul_left (by nlinarith only [h]) hu
  calc _ ≤ _ := hb
       _ ≤ (3*(Fintype.card K : ℤ)^2)*(Fintype.card K : ℤ) := by gcongr
       _ = _ := by ring

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.scale_invariant
#print axioms Green51QuarticGraphs.scaled_injective
#print axioms Green51QuarticGraphs.pointwise_fourth
