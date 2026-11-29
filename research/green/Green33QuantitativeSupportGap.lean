import Green33SupportRowRounding
import Green33CyclicRowPatternExclusion
import Green33OmittedClassOptimum

/-! Every support using and omitting at least two classes has an explicit
gap in the cyclic convolution-floor inequality. The gap is uniform in
both the weights and the choice of the support. -/
namespace Green33SupportStability
open Finset Green33SupportProfile
open scoped Classical

theorem normalized_gap (M:ℕ+) (S:Finset (ZMod M)) (w:ZMod M→ℝ) (t:ℝ)
    (two:2≤S.card) (missing:S.card<M.val-1) (onS:∀ x∉S,w x=0)
    (mass:(∑ x,w x)=(S.card:ℝ)) (floor:∀ z,t≤row w z) :
    1≤25*(min S.card Sᶜ.card:ℕ)*((S.card:ℝ)*(S.card-1)-((M:ℝ)-1)*t) := by
  have : Nontrivial (ZMod M) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [ZMod.card];omega)
  have width:1 ≤ min S.card Sᶜ.card := by rw [le_min_iff,card_compl,ZMod.card];omega
  by_contra! small
  obtain ⟨c,L,center,off⟩:=rounded_pattern S w t onS mass floor width (by simpa only [ZMod.card] using small)
  exact no_cyclic_pattern M S two missing c L center off

theorem quantitative_gap (M:ℕ+) (S:Finset (ZMod M)) (w:ZMod M→ℝ) (t:ℝ)
    (two:2≤S.card) (missing:S.card<M.val-1) (onS:∀ x∉S,w x=0)
    (floor:∀ z,t≤row w z) :
    (∑ x,w x)^2≤25*(S.card:ℝ)*(min S.card Sᶜ.card:ℕ)*
      (((S.card:ℝ)-1)*(∑ x,w x)^2-S.card*((M:ℝ)-1)*t) := by
  let W:=∑ x,w x
  let s:ℝ:=S.card
  let r:ℝ:=(min S.card Sᶜ.card:ℕ)
  change W^2≤25*s*r*((s-1)*W^2-s*((M:ℝ)-1)*t)
  by_cases zero:W=0
  · have old:=support_floor S w t onS floor
    rw [ZMod.card] at old
    change s*((M:ℝ)-1)*t≤(s-1)*W^2 at old
    have nn:0≤(s-1)*W^2-s*((M:ℝ)-1)*t:=sub_nonneg.mpr old
    have p:0≤25*s*r:=by dsimp only [s,r];positivity
    exact (by rw [zero];norm_num : W^2=0).le.trans (mul_nonneg p nn)
  let c:=s/W
  let u (x:ZMod M):ℝ:=c*w x
  have mass:(∑ x,u x)=s := by dsimp only [u,c,W];rw [←mul_sum,div_mul_cancel₀ _ zero]
  have outside (x:ZMod M) (no:x∉S) : u x=0 := by simp [u,onS x no]
  have fit (z:ZMod M) : c^2*t≤row u z := by
    rw [show row u z=c^2*row w z from scale_row w c z]
    exact mul_le_mul_of_nonneg_left (floor z) (sq_nonneg _)
  have h:=normalized_gap M S u (c^2*t) two missing outside mass fit
  have sq:c^2*W^2=s^2 := by dsimp only [c];rw [←mul_pow,div_mul_cancel₀ _ zero]
  change 1≤25*r*(s*(s-1)-((M:ℝ)-1)*(c^2*t)) at h
  calc
    W^2 ≤ (25*r*(s*(s-1)-((M:ℝ)-1)*(c^2*t)))*W^2 := by
      simpa using mul_le_mul_of_nonneg_right h (sq_nonneg W)
    _ = 25*r*(s*(s-1)*W^2-((M:ℝ)-1)*t*(c^2*W^2)) := by ring
    _ = _ := by rw [sq];ring

#print axioms normalized_gap
#print axioms quantitative_gap
end Green33SupportStability
