import Green40RadiusTwoBall

/-! # Relative one-coordinate growth of a fixed-radius binary Hamming ball -/

open Finset Filter Topology Green40 Green40RadiusTwoBall
open scoped Classical

namespace Green40BallVolumeGrowth

noncomputable def vol (r N : ℕ) := Nat.card (hammingBall N r)

private lemma tagged_ext {α ι : Type*} (T : ι → Finset α) {i j : ι} {s : ↥(T i)} {t : ↥(T j)}
    (h : i=j) (eq : s.val=t.val) : (⟨i,s⟩ : Σ k, ↥(T k)) = ⟨j,t⟩ := by
  subst j
  cases Subtype.ext eq
  rfl

theorem vol_eq (r N : ℕ) : vol r N=∑ i : Fin (r+1), N.choose i.val := by
  classical
  let T (i : Fin (r+1)) := (univ : Finset (Fin N)).powersetCard i.val
  let e : hammingBall N r ≃ Σ i : Fin (r+1), ↥(T i) := {
    toFun := fun x => ⟨⟨(support x.val).card,by have h : (support x.val).card≤r := x.property; omega⟩,
      ⟨support x.val,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩⟩
    invFun := fun ⟨i,s⟩ => ⟨bits s.val,show (support (bits s.val)).card≤r by
      rw [support_bits,(mem_powersetCard.mp s.property).2]; omega⟩
    left_inv := fun x => Subtype.ext (bits_support _)
    right_inv := by
      rintro ⟨i,s⟩
      apply tagged_ext T
      · apply Fin.ext
        change (support (bits s.val)).card=i.val
        rw [support_bits,(mem_powersetCard.mp s.property).2]
      · exact support_bits s.val }
  rw [vol,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp [T]

lemma vol_pos (r N : ℕ) : 0<vol r N := by
  have : Nonempty (hammingBall N r) := ⟨⟨0,show hammingNorm (0:𝔽₂ N)≤r by simp⟩⟩
  exact Nat.card_pos

theorem vol_mono (r : ℕ) : Monotone (vol r) := by
  intro a b h
  simp only [vol_eq]
  exact sum_le_sum fun i _ => Nat.choose_le_choose _ h

theorem vol_unbounded {r : ℕ} (hr : 0<r) : Tendsto (vol r) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro n
  refine ⟨n,fun a ha => ha.trans ?_⟩
  rw [vol_eq]
  have h := single_le_sum (f:=fun i : Fin (r+1) => a.choose i.val)
    (fun i _ => Nat.zero_le _) (mem_univ (⟨1,by omega⟩ : Fin (r+1)))
  simpa using h

/-- Count extensions of low-weight words by the proportion of coordinates
that can be removed without changing the support. -/
theorem volume_step_bound (r N : ℕ) :
    (N+1-r)*vol r (N+1) ≤ (N+1)*vol r N := by
  simp only [vol_eq,mul_sum]
  apply sum_le_sum
  intro i _
  calc
    (N+1-r)*(N+1).choose i ≤ (N+1-i.val)*(N+1).choose i :=
      Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by omega : i.val ≤ r) _)
    _ = (N+1)*N.choose i := by rw [mul_comm,←Nat.choose_mul_succ_eq,mul_comm]

/-- For every fixed radius the ball volume increases by a relative factor
tending to one at each extra coordinate. -/
theorem relative_volume (r : ℕ) :
    Tendsto (fun N => (vol r (N+1):ℝ)/vol r N) atTop (𝓝 1) := by
  have grows : Tendsto (fun n : ℕ => (n:ℝ)+1-r) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (1-(r:ℝ)) (tendsto_natCast_atTop_atTop (R:=ℝ))).congr
      (fun _ => by ring)
  have hi := (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_const_nhds (x:=(r:ℝ)) |>.div_atTop grows)
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards with N
    rw [le_div_iff₀ (by exact_mod_cast vol_pos r N : (0:ℝ)<vol r N),one_mul]
    exact_mod_cast vol_mono r (Nat.le_succ N)
  · filter_upwards [eventually_ge_atTop r] with N hN
    have vh : (0:ℝ)<vol r N := by exact_mod_cast vol_pos r N
    have hrn : (r:ℝ)<(N:ℝ)+1 := by exact_mod_cast (show r<N+1 by omega)
    have pos := sub_pos.mpr hrn
    have bound := volume_step_bound r N
    have bound' : ((N:ℝ)+1-r)*vol r (N+1)≤((N:ℝ)+1)*vol r N := by
      exact_mod_cast (show ((N+1:ℕ)-r:ℤ)*(vol r (N+1):ℤ)≤(N+1:ℕ)*(vol r N:ℤ) by
        rw [←Int.ofNat_sub (by omega : r≤N+1)]; exact_mod_cast bound)
    change _ ≤ 1+(r:ℝ)/((N:ℝ)+1-r)
    rw [add_div' _ _ _ (ne_of_gt pos),div_le_div_iff₀ vh pos]
    nlinarith

#print axioms vol_eq
#print axioms vol_unbounded
#print axioms relative_volume
end Green40BallVolumeGrowth
