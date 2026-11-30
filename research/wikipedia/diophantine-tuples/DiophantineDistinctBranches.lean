import DiophantineFixedPairOrbits

/-! # Distinct branches for extensions of a fixed Diophantine pair -/

namespace DiophantineTuple.RegularDescent

theorem regular_strictMono (a b : ℕ) : StrictMono (regularExtension a b) := by
  intro c d h
  unfold regularExtension
  have hroot : Nat.sqrt ((a*b+1)*(a*c+1)*(b*c+1)) ≤
      Nat.sqrt ((a*b+1)*(a*d+1)*(b*d+1)) := by
    apply Nat.sqrt_le_sqrt
    gcongr
  have hm := Nat.mul_le_mul_left (2*a*b) h.le
  omega

theorem beyond_seed {a b : ℕ} (ha : 0 < a) (c : ℕ) : b < regularExtension a b c := by
  unfold regularExtension
  omega

/-- The seed and iteration count are both uniquely determined by the third entry. -/
theorem orbit_unique {a b : ℕ} (ha : 0 < a) {e f : ℕ} (he : e ≤ b) (hf : f ≤ b)
    (k l : ℕ) (h : (regularExtension a b)^[k] e = (regularExtension a b)^[l] f) :
    e=f ∧ k=l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact ⟨h,rfl⟩
    | succ l =>
      rw [Function.iterate_zero_apply,Function.iterate_succ_apply'] at h
      have ht := beyond_seed (b:=b) ha ((regularExtension a b)^[l] f)
      omega
  | succ k ih =>
    cases l with
    | zero =>
      rw [Function.iterate_zero_apply,Function.iterate_succ_apply'] at h
      have ht := beyond_seed (b:=b) ha ((regularExtension a b)^[k] e)
      omega
    | succ l =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
      obtain ⟨hef,hkl⟩ := ih l ((regular_strictMono a b).injective h)
      exact ⟨hef,congrArg Nat.succ hkl⟩

theorem complete_triple {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : IsSquare (a*b+1)) :
    IsIntegralDiophantineTuple {a,b,c} ↔
      ∃! z : ℕ × ℕ, z.1 ≤ b ∧ Compatible a b z.1 ∧ (regularExtension a b)^[z.2] z.1 = c := by
  have hac := hab.trans hbc
  have iff : IsIntegralDiophantineTuple {a,b,c} ↔ Compatible a b c := by
    constructor
    · intro h
      exact ⟨h.2 a (by simp) c (by simp) hac.ne,h.2 b (by simp) c (by simp) hbc.ne⟩
    · intro h
      constructor
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> omega
      · intro x hx y hy hxy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
          first | exact (hxy rfl).elim | exact hr | exact h.1 | exact h.2 |
            simpa only [Nat.mul_comm] using hr | simpa only [Nat.mul_comm] using h.1 |
            simpa only [Nat.mul_comm] using h.2
  rw [iff,orbit_iff ha hab.le hr]
  constructor
  · rintro ⟨e,he,hce,k,hk⟩
    refine ⟨(e,k),⟨he,hce,hk⟩,?_⟩
    rintro ⟨f,l⟩ ⟨hf,_,hl⟩
    have hh := orbit_unique ha hf he l k (hl.trans hk.symm)
    exact Prod.ext hh.1 hh.2
  · rintro ⟨⟨e,k⟩,⟨he,hce,hk⟩,_⟩
    exact ⟨e,he,hce,k,hk⟩

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.regular_strictMono
#print axioms DiophantineTuple.RegularDescent.beyond_seed
#print axioms DiophantineTuple.RegularDescent.orbit_unique
#print axioms DiophantineTuple.RegularDescent.complete_triple
