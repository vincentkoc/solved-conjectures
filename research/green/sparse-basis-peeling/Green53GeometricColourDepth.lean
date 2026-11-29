import Green53PeelingOrientation

/-! # Logarithmic depth for bounded-load coordinate orientations -/

open scoped Pointwise

namespace Green53ThinBasisPeeling
open Finset Green53SparseFrameReadings
open scoped Classical
variable {E J : Type*} [Fintype E] [Fintype J]

def peelCost (B K : ℕ) := 2*(2*(B*K)*B+1)

theorem geometric_step {C a b y : ℕ} (cp : 0<C) (split : b+y=a) (cover : a ≤ C*y) :
    C*b ≤ (C-1)*a := by
  have sum : C*b+C*y=C*a := by rw [←Nat.mul_add,split]
  have prev : (C-1)*a+a=C*a := by
    calc
      _ = (C-1+1)*a := by ring
      _ = _ := by rw [Nat.sub_add_cancel cp]
  omega

theorem grow_depth {C a b l : ℕ} (ap : 0<a) (shrink : C*b ≤ (C-1)*a)
    (ind : l=0 ∨ C^(l-1) ≤ b*(C-1)^(l-1)) :
    C^l ≤ a*(C-1)^l := by
  rcases l with _|h
  · simpa using (show 1≤a by omega)
  · rcases ind with bad|ok
    · omega
    simp only [Nat.add_one_sub_one] at ok
    calc
      _ = C*C^h := by rw [pow_succ]; ring
      _ ≤ C*(b*(C-1)^h) := Nat.mul_le_mul_left _ ok
      _ = (C*b)*(C-1)^h := by ring
      _ ≤ ((C-1)*a)*(C-1)^h := Nat.mul_le_mul_right _ shrink
      _ = _ := by rw [pow_succ]; ring

theorem geometric_schedule (S : E → Finset J) (non : ∀ e, (S e).Nonempty) (B K : ℕ)
    (width : ∀ e, (S e).card ≤ B) (mass : ∀ U, (internalRows S U).card ≤ K*U.card) (U : Finset J) :
    ∃ L, Nonempty (Schedule S U (2*(B*K)) L) ∧
      (L=0 ∨ (peelCost B K)^(L-1) ≤ U.card*(peelCost B K-1)^(L-1)) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|pos
    · have van : internalRows S ∅=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨j,hj⟩ := non e
        exact notMem_empty j ((mem_filter.mp he).2 hj)
      refine ⟨0,⟨{col:=fun _ => 0, pivot:=fun e => (non e).choose, small:=?_,orient:=?_, load:=?_}⟩,Or.inl rfl⟩
      · simp
      · simp [van]
      · simp [van]
    · obtain ⟨Y,sub,cover,load,single⟩ := independent_peel S U B K width (mass U)
      have ys : Y.Nonempty := by
        by_contra! hz
        rw [hz,card_empty,mul_zero] at cover
        exact (not_lt_of_ge cover) (card_pos.mpr pos)
      have split := card_sdiff_add_card_eq_card sub
      have lt : (U \ Y).card < U.card := by have py := card_pos.mpr ys; omega
      have strict : U \ Y ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun eq => (lt.ne (congrArg card eq))⟩
      obtain ⟨l,⟨prev⟩,ind⟩ := ih (U \ Y) strict
      refine ⟨l+1,⟨extend_schedule S U Y _ l prev load single⟩,Or.inr ?_⟩
      simp only [Nat.add_one_sub_one]
      exact grow_depth (card_pos.mpr pos) (geometric_step (C:=peelCost B K) (by simp [peelCost]) split cover) ind
end Green53ThinBasisPeeling

#print axioms Green53ThinBasisPeeling.peelCost
#print axioms Green53ThinBasisPeeling.geometric_step
#print axioms Green53ThinBasisPeeling.grow_depth
#print axioms Green53ThinBasisPeeling.geometric_schedule
