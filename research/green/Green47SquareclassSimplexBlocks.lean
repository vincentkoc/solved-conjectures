import Mathlib

/-! Multiplicative simplex blocks. Adjoining a new prime doubles the set of
labels and multiplies each character sum by one plus its sign at that prime. -/

namespace Green47SquareclassSimplexBlocks

open Finset

theorem odd_prime_factor {q x : ℕ} (hq : q.Prime) (notDiv : ¬q∣x) : ¬IsSquare (q*x) := by
  rintro ⟨y,eq⟩
  have dd : q∣y*y := eq ▸ dvd_mul_right q x
  have one := (hq.dvd_mul.mp dd).elim id id
  obtain ⟨z,rfl⟩ := one
  have same : q*x=q*(q*(z*z)) := by rw [eq]; ring
  exact notDiv ⟨z*z,Nat.eq_of_mul_eq_mul_left hq.pos same⟩

theorem char_lower {p : ℕ} [Fact p.Prime] (a : ℤ) : -1 ≤ legendreSym p a := by
  by_cases h : (a:ZMod p)=0
  · rw [(legendreSym.eq_zero_iff p a).mpr h]; decide
  · rcases legendreSym.eq_one_or_neg_one p h with h|h <;> omega

theorem block (d : ℕ) : ∃ F : Finset ℕ, 1∈F ∧ F.card=2^d ∧ (∀ x∈F, 0 < x) ∧
    (∀ x∈F, IsSquare x → x=1) ∧
    ∀ p : ℕ, ∀ pp : p.Prime, 0 ≤ ∑ x ∈ F, @legendreSym p ⟨pp⟩ x := by
  classical
  induction d with
  | zero =>
    refine ⟨{1},by simp,by simp,by simp,by simp,?_⟩
    intro p pp
    let : Fact p.Prime := ⟨pp⟩
    simp
  | succ d ih =>
    obtain ⟨F,one,size,pos,onlyOne,chars⟩ := ih
    obtain ⟨q,large,prime⟩ := Nat.exists_infinite_primes (F.sup id+1)
    have below (x : ℕ) (hx : x∈F) : x < q := by
      have bound : x ≤ F.sup id := le_sup (f := id) hx
      omega
    let Q := F.image (fun x => q*x)
    have inj : Function.Injective (fun x : ℕ => q*x) := fun _ _ eq =>
      Nat.eq_of_mul_eq_mul_left prime.pos eq
    have dis : Disjoint F Q := by
      apply disjoint_left.mpr
      intro x hx hxq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hxq
      have lower : q ≤ q*a := Nat.le_mul_of_pos_right q (pos a ha)
      exact (not_le.mpr (below _ hx)) lower
    refine ⟨F ∪ Q,mem_union_left _ one,?_,?_,?_,?_⟩
    · rw [card_union_of_disjoint dis,show Q.card=F.card from card_image_of_injective _ inj,size,pow_succ]
      omega
    · intro x hx
      rcases mem_union.mp hx with h|h
      · exact pos x h
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h; exact Nat.mul_pos prime.pos (pos a ha)
    · intro x hx hs
      rcases mem_union.mp hx with h|h
      · exact onlyOne x h hs
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact False.elim (odd_prime_factor prime (Nat.not_dvd_of_pos_of_lt (pos a ha) (below a ha)) hs)
    · intro p pp
      let : Fact p.Prime := ⟨pp⟩
      rw [sum_union dis,show (∑ x ∈ Q, legendreSym p x)=
        legendreSym p q * ∑ a ∈ F, legendreSym p a by
          dsimp only [Q]
          rw [sum_image (fun _ _ _ _ h => inj h),mul_sum]
          apply sum_congr rfl; intro a _
          rw [Nat.cast_mul,legendreSym.mul],←one_add_mul]
      exact mul_nonneg (by linarith [char_lower (p := p) q]) (chars p pp)

end Green47SquareclassSimplexBlocks

#print axioms Green47SquareclassSimplexBlocks.odd_prime_factor
#print axioms Green47SquareclassSimplexBlocks.char_lower
#print axioms Green47SquareclassSimplexBlocks.block
