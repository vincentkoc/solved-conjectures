import ColossalCollisionBox

/-! A finite prime-normalized exceptional-set estimate for the original consecutive relation. -/

set_option pp.fullNames true

open Real Finset
open scoped Finset

namespace ColossallyAbundantNumber.PrimeTransitions

def Realized (p : ℕ) : Prop :=
  ∃ m : ℕ, ¬p ∣ m ∧ AreConsecutiveColossallyAbundant m (p*m)

noncomputable def exceptions (X : ℕ) : Finset ℕ := by
  classical
  exact X.primesLE.filter (fun p => ¬Realized p)

private noncomputable def coordinates (X : ℕ) : Finset (ℕ×ℕ) :=
  ((Nat.sqrt (2*(X+1))).primesLE ×ˢ {1}) ∪ (Icc 1 (cubicBound X) ×ˢ range (levelBound X))

private theorem witness {p X : ℕ} (mem : p ∈ exceptions X) (gt : 2<p) :
    ∃ t ∈ coordinates X, t.1.Prime ∧ (t.1:ℝ)^first p=marginal t.1 t.2 := by
  classical
  obtain ⟨pm,bad⟩ := mem_filter.mp mem
  obtain ⟨lt,hp⟩ := Nat.mem_primesLE.mp pm
  have nis : ¬IsolatedFirst p := fun i => bad (realizes_prime hp gt i)
  unfold IsolatedFirst at nis
  push Not at nis
  obtain ⟨q,hq,ne,j,h⟩ := nis
  refine ⟨(q,j),?_,hq,h⟩
  rcases collision_box hp hq lt ne h with ⟨eq,l⟩|⟨_,l,u⟩
  · exact mem_union_left _ (mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨l,hq⟩,mem_singleton.mpr eq⟩)
  · exact mem_union_right _ (mem_product.mpr ⟨mem_Icc.mpr ⟨hq.pos,u⟩,mem_range.mpr l⟩)

/-- Among primes through X the displayed count is the only loss needed to realize
a coprime first entry as a ratio of consecutive weakly colossally abundant numbers. -/
theorem finite_exceptions (X : ℕ) :
    (exceptions X).card ≤ 1 + (Nat.sqrt (2*(X+1))).primeCounting + cubicBound X*levelBound X := by
  classical
  let b := (exceptions X).filter (fun p => 2<p)
  have sub : exceptions X ⊆ insert 2 b := by
    intro p hp
    have lb := Nat.two_le_of_mem_primesLE (mem_filter.mp hp).1
    by_cases eq : p=2
    · exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hp,by omega⟩))
  have witnesses (p : b) := witness (mem_filter.mp p.property).1 (mem_filter.mp p.property).2
  choose f hf spec using witnesses
  let F (p : b) : coordinates X := ⟨f p,hf p⟩
  have inj : Function.Injective F := by
    intro x y e
    have fe : f x=f y := congrArg Subtype.val e
    have px := Nat.one_lt_of_mem_primesLE (mem_filter.mp (mem_filter.mp x.property).1).1
    have py := Nat.one_lt_of_mem_primesLE (mem_filter.mp (mem_filter.mp y.property).1).1
    have ex := (spec x).2
    rw [fe] at ex
    exact Subtype.ext (first_of_tie px py (spec y).1.one_lt ex (spec y).2)
  have bc := card_le_card_of_injective inj
  have cc := card_union_le ((Nat.sqrt (2*(X+1))).primesLE ×ˢ ({1}:Finset ℕ))
    (Icc 1 (cubicBound X) ×ˢ range (levelBound X))
  change b.card ≤ (coordinates X).card at bc
  change (coordinates X).card ≤ _ at cc
  simp only [card_product,card_singleton,mul_one,Nat.primesLE_card_eq_primeCounting,
    Nat.card_Icc,add_tsub_cancel_right,card_range] at cc
  have up := (card_le_card sub).trans (card_insert_le 2 b)
  omega

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.finite_exceptions
