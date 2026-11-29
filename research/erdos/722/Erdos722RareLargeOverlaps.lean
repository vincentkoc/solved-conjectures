import Erdos722RelabelledOverlapTail

/-! The fraction of global relabellings reaching a quadratic-scale intersection. -/
namespace Erdos722.GlobalOverlap
open Finset Equiv
open scoped Classical
noncomputable section

def upperShare {v : ℕ} (D T : Finset (Finset (Fin v))) (h : ℝ) : ℝ :=
  ((univ.filter fun g : Perm (Fin v) => h≤(common D T g:ℝ)).card:ℝ)/Fintype.card (Perm (Fin v))

theorem quadratic_tail {v : ℕ} (large : 17≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) :
    upperShare D T ((v:ℝ)/4*mean5 v)≤2560/(v:ℝ)^3 := by
  have hv : (17:ℝ)≤v := by exact_mod_cast large
  have vp : (0:ℝ)<v := by linarith
  have mp : 0≤mean5 v := by linarith only [mean5_lower (x:=v) (by linarith),hv]
  have sub : upperShare D T ((v:ℝ)/4*mean5 v)≤tailShare D T ((v:ℝ)/8*mean5 v) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr (card_le_card _)
    intro g hg
    have h := (mem_filter.mp hg).2
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    apply le_trans _ (le_abs_self _)
    have diff := mul_nonneg (show 0≤(v:ℝ)/8-1 by linarith) mp
    linarith only [h,diff]
  apply sub.trans ((relative_tail large d t (ε:=(v:ℝ)/8) (by positivity)).trans _)
  have h7 : (7:ℝ)≤v-10 := by linarith
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7) h7 2
  have positive : (0:ℝ)<((v:ℝ)-10)^2 := by positivity
  have small : 16/((v:ℝ)-10)^2≤1/3 := (div_le_iff₀ positive).mpr (by linarith only [sq])
  calc 30*(1+16/((v:ℝ)-10)^2)/(((v:ℝ)/8)^2*v)
        ≤ 30*(1+1/3)/(((v:ℝ)/8)^2*v) := by gcongr
       _ = 2560/(v:ℝ)^3 := by ring

#print axioms upperShare
#print axioms quadratic_tail
end
end Erdos722.GlobalOverlap
