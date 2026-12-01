import Erdos33ResidueProgressionBounds

/-! Group the possible square roots by their residue and sum the regularized
inverse-square-root weight over each progression. -/

open Finset Real Erdos33ArcsineSteps Erdos33ResidueProgressionBounds

namespace Erdos33SquareRootWeights

def roots {q : ℕ} [NeZero q] (i z : ZMod q) : ℕ :=
  (univ.filter (fun t : ZMod q => i+t^2=z)).card

theorem total_roots {q : ℕ} [NeZero q] (i : ZMod q) : ∑ z,roots i z=q := by
  simp only [roots,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp [ZMod.card]

def row {q : ℕ} [NeZero q] (i a : ZMod q) := ∑ b : ZMod q,roots i (a+b^2)

def indices {q : ℕ} [NeZero q] (X a : ℕ) (b : ZMod q) : Finset ℕ :=
  let v := Nat.sqrt (X-a)
  if b.val ≤ v then range ((v-b.val)/q+1) else ∅

theorem root_membership {q X a s : ℕ} [NeZero q] (bound : a+s^2 ≤ X) :
    s/q∈indices X a (s:ZMod q) := by
  have h : s ≤ Nat.sqrt (X-a) := Nat.le_sqrt.mpr (by nlinarith only [Nat.le_sub_of_add_le' bound])
  have hq := NeZero.pos q
  have eq := Nat.mod_add_div s q
  have hr : s%q ≤ Nat.sqrt (X-a) := (Nat.mod_le _ _).trans h
  simp only [indices,ZMod.val_natCast,if_pos hr,mem_range]
  have cmp : s/q*q ≤ Nat.sqrt (X-a)-s%q := by
    rw [mul_comm]
    omega
  have := (Nat.le_div_iff_mul_le hq).mpr cmp
  omega

theorem root_upper {q : ℕ} [NeZero q] (X a : ℕ) (ha : a ≤ X) (b : ZMod q)
    {t : ℝ} (tp : 0<t) :
    (∑ j∈indices X a b,target ((X:ℝ)+t^2) ((a:ℝ)+((b.val:ℝ)+q*j)^2)) ≤
      π/(2*q)+1/t := by
  let v := Nat.sqrt (X-a)
  by_cases h : b.val ≤ v
  · let J := (v-b.val)/q
    have hj : b.val+q*J ≤ v := by
      dsimp [J]
      have := Nat.mul_div_le (v-b.val) q
      omega
    have hs := Nat.sqrt_le (X-a)
    change v*v ≤ X-a at hs
    have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
    have bd : (b.val+q*J)^2 ≤ X-a := (Nat.pow_le_pow_left hj 2).trans (by simpa [sq] using hs)
    have bd' : ((b.val:ℝ)+(q:ℝ)*J)^2 ≤ (X:ℝ)-a := by exact_mod_cast bd
    have up := progression_upper (Y:=(X:ℝ)+t^2-a) (Nat.cast_nonneg b.val) hq tp J (by linarith only [bd'])
    change (∑ j∈(if b.val ≤ v then range (J+1) else ∅),_) ≤ _
    rw [if_pos h]
    simpa only [target,mass,sub_add_eq_sub_sub] using up
  · simp only [indices,show ¬b.val ≤ Nat.sqrt (X-a) from h,if_false,sum_empty]
    positivity

theorem sum_through {α β : Type*} [DecidableEq β] {I : Finset α} {S : Finset β}
    (f : α → β) (sub : ∀ x∈I,f x∈S) (inj : Set.InjOn f I)
    (g : β → ℝ) (nn : ∀ z∈S,0 ≤ g z) :
    ∑ x∈I,g (f x) ≤ ∑ z∈S,g z := by
  classical
  rw [←sum_image inj]
  apply sum_le_sum_of_subset_of_nonneg
  · rintro _ hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact sub x hx
  · exact fun z hz _ => nn z hz

end Erdos33SquareRootWeights
