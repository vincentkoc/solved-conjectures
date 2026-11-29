import CunninghamBalancedTerminalOrders

/-! At gap two, the order of two decides exclusive terminal divisibility for unequal lengths. -/
namespace CunninghamChain.PairedRough

/-- At an assigned terminal of index a, the opposite side is protected through index b.
For even order the first collision there is a half-period from the assigned index. -/
def terminalOrderTest (q a b : ℕ) : Prop :=
  let d := orderOf (2 : ZMod q)
  q ≠ 2 ∧ a < d ∧ (Odd d ∨ b < (a + d / 2) % d)

private def rootAt (q a b : ℕ) : Prop :=
  ∃ y : ZMod q, (∀ i < a, (2 : ZMod q)^i * y ≠ 1) ∧
    (∀ j ≤ b, (2 : ZMod q)^j * y ≠ -1) ∧ (2 : ZMod q)^a * y = 1

private lemma signed_root (q k l : ℕ) (side : Bool) :
    (∃ x : ZMod q, avoids 2 k l q x ∧ terminalResidue 2 k l q side x = 0 ∧
      terminalResidue 2 k l q (!side) x ≠ 0) ↔
      rootAt q (if side then k else l) (if side then l else k) := by
  have shift (x : ZMod q) : x+(2:ℕ)-1=x+1 := by push_cast; ring
  have plus (x : ZMod q) : terminalResidue 2 k l q true x=0 ↔
      (2:ZMod q)^k*(x+1)=1 := by
    change residue q (2^k) (base 2 true k) x=0 ↔ _
    rw [residue_site]; simp only [if_true,sub_eq_zero]
  have minus (x : ZMod q) : terminalResidue 2 k l q false x=0 ↔
      (2:ZMod q)^l*(x+1)= -1 := by
    change residue q (2^l) (base 2 false l) x=0 ↔ _
    rw [residue_site]; simp only [Bool.false_eq_true,if_false,shift,add_eq_zero_iff_eq_neg]
  cases side
  · simp only [Bool.not_false,Bool.false_eq_true,if_false,ne_eq,avoids,shift,minus,plus,rootAt]
    constructor
    · rintro ⟨x,⟨u,v⟩,h,e⟩
      refine ⟨-(x+1),fun i hi => ?_,fun j hj => ?_,?_⟩
      · simpa only [mul_neg,neg_eq_iff_eq_neg] using v i hi
      · have safe := (lt_or_eq_of_le hj).elim (u j) (fun eq => eq ▸ e)
        simpa only [mul_neg,neg_inj] using safe
      · simpa only [mul_neg,neg_eq_iff_eq_neg] using h
    · rintro ⟨y,u,v,h⟩
      refine ⟨-y-1,⟨fun j hj => ?_,fun i hi => ?_⟩,?_,?_⟩
      · simpa [neg_eq_iff_eq_neg] using v j hj.le
      · simpa using u i hi
      · simpa using h
      · simpa [neg_eq_iff_eq_neg] using v k le_rfl
  · simp only [Bool.not_true,if_true,ne_eq,avoids,shift,plus,minus,rootAt]
    constructor
    · rintro ⟨x,⟨u,v⟩,h,e⟩
      exact ⟨x+1,u,fun j hj => (lt_or_eq_of_le hj).elim (v j) (fun eq => eq ▸ e),h⟩
    · rintro ⟨y,u,v,h⟩
      exact ⟨y-1,⟨by simpa using u,by simpa using fun j hj => v j (Nat.le_of_lt hj)⟩,
        by simpa using h,by simpa using v l le_rfl⟩

private lemma normalized_powers {q a b : ℕ} [Fact q.Prime] (two : (2 : ZMod q) ≠ 0) :
    rootAt q a b ↔ (∀ i < a, (2:ZMod q)^i ≠ 2^a) ∧ (∀ j ≤ b, (2:ZMod q)^j ≠ -(2^a)) := by
  have unit := pow_ne_zero a two
  constructor
  · rintro ⟨y,u,v,h⟩
    refine ⟨fun i hi bad => u i hi (bad ▸ h), fun j hj bad => v j hj ?_⟩
    rw [bad,neg_mul,h]
  · rintro ⟨u,v⟩
    refine ⟨(2^a)⁻¹,fun i hi => ?_,fun j hj => ?_,mul_inv_cancel₀ unit⟩
    · simpa only [←div_eq_mul_inv,ne_eq,div_eq_iff unit,one_mul] using u i hi
    · simpa only [←div_eq_mul_inv,ne_eq,div_eq_iff unit,neg_one_mul] using v j hj

private lemma index_before_period {q a : ℕ} (finite : IsOfFinOrder (2 : ZMod q)) :
    (∀ i < a, (2:ZMod q)^i ≠ 2^a) ↔ a < orderOf (2 : ZMod q) := by
  let d := orderOf (2 : ZMod q)
  have positive : 0<d := finite.orderOf_pos
  constructor
  · intro h
    by_contra! le
    have before : a%d < a := (Nat.mod_lt _ positive).trans_le le
    exact h _ before (pow_mod_orderOf _ _)
  · intro small i hi eq
    have collision := finite.pow_inj_mod.mp eq
    rw [Nat.mod_eq_of_lt (hi.trans small),Nat.mod_eq_of_lt small] at collision
    omega

private lemma opposite_first_hit {q a b : ℕ} (hp : q.Prime) (oddPrime : q≠2)
    (finite : IsOfFinOrder (2 : ZMod q)) :
    (∀ j ≤ b, (2 : ZMod q)^j ≠ -(2^a)) ↔
      Odd (orderOf (2 : ZMod q)) ∨
      b < (a + orderOf (2 : ZMod q)/2) % orderOf (2 : ZMod q) := by
  let : Fact q.Prime := ⟨hp⟩
  let : Fact (2<q) := ⟨by have := hp.two_le; omega⟩
  let d := orderOf (2 : ZMod q)
  have positive : 0<d := finite.orderOf_pos
  have cycle (i : ℕ) : ((2 : ZMod q)^i)^d=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  rcases Nat.even_or_odd d with even | odd
  · have twice : d/2*2=d := by obtain ⟨n,hn⟩ := even; omega
    have half : (2 : ZMod q)^(d/2)= -1 := by
      have square : ((2:ZMod q)^(d/2))^2=1 := by rw [←pow_mul,twice,pow_orderOf_eq_one]
      apply (sq_eq_one_iff.mp square).resolve_left
      intro one
      have le := Nat.le_of_dvd (show 0<d/2 by omega) (orderOf_dvd_of_pow_eq_one one)
      change d≤d/2 at le
      omega
    have phase : -(2:ZMod q)^a=2^(a+d/2) := by rw [pow_add,half,mul_neg_one]
    have noOdd : ¬Odd d := by intro ⟨n,hn⟩; obtain ⟨m,hm⟩ := even; omega
    change _ ↔ Odd d ∨ b < (a+d/2)%d
    rw [or_iff_right noOdd]
    constructor
    · intro clear
      by_contra! le
      exact clear _ le (phase ▸ pow_mod_orderOf _ _)
    · intro before j hj bad
      rw [phase] at bad
      have congr := finite.pow_inj_mod.mp bad
      have bottom : j<d := (hj.trans_lt before).trans (Nat.mod_lt _ positive)
      change j%d=(a+d/2)%d at congr
      rw [Nat.mod_eq_of_lt bottom] at congr
      omega
  · refine ⟨fun _ => Or.inl odd,fun _ j _ bad => ?_⟩
    have h := congrArg (fun z : ZMod q => z^d) bad
    rw [cycle,odd.neg_pow,cycle] at h
    exact ZMod.neg_one_ne_one h.symm

/-- For an odd prime of order d, the assigned side first returns after d steps.
The opposite side never hits the root if d is odd. If d is even its first hit
has index (a+d/2) modulo d, and that index must exceed the opposite length. -/
theorem gap_two_terminal_order_iff {q k l : ℕ} (hp : q.Prime) (hk : 0<k) (hl : 0<l) (side : Bool) :
    terminalCongruences 2 k l q side ↔
      terminalOrderTest q (if side then k else l) (if side then l else k) := by
  by_cases oddPrime : q=2
  · subst q; exact ⟨fun h => (h.1 rfl).elim,fun h => (h.1 rfl).elim⟩
  let : Fact q.Prime := ⟨hp⟩
  have two : (2:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr
    ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr oddPrime)
  have finite : IsOfFinOrder (2:ZMod q) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q-1,by have := hp.two_le; omega,ZMod.pow_card_sub_one_eq_one two⟩
  rw [←terminal_root_iff hk hl hp side,signed_root,normalized_powers two,
    index_before_period finite,opposite_first_hit hp oddPrime finite]
  exact (and_iff_right oddPrime).symm

#print axioms gap_two_terminal_order_iff

/-- All exclusive terminal assignments at gap two for arbitrary positive lengths. -/
theorem gap_two_assigned_orders_iff {k l : ℕ} (hk : 0<k) (hl : 0<l) {U V : Finset ℕ}
    (primes : ∀ q∈U∪V, q.Prime) :
    assignedLocalTest 2 k l U V ↔ Disjoint U V ∧
      (∀ q∈U, terminalOrderTest q k l) ∧ (∀ q∈V, terminalOrderTest q l k) := by
  have localOK : localTest 2 k l := by
    intro q hq
    let : Fact q.Prime := ⟨Nat.prime_of_mem_primesLE hq⟩
    refine ⟨-1,?_⟩
    have zero : (-1:ZMod q)+2-1=0 := by ring
    simp [avoids,zero]
  rw [assignedLocalTest_iff_congruences hk hl primes,and_iff_right localOK]
  apply and_congr_right'; apply and_congr
  · exact forall_congr' fun q => forall_congr' fun hq =>
      gap_two_terminal_order_iff (primes q (Finset.mem_union_left V hq)) hk hl true
  · exact forall_congr' fun q => forall_congr' fun hq =>
      gap_two_terminal_order_iff (primes q (Finset.mem_union_right U hq)) hk hl false

#print axioms gap_two_assigned_orders_iff
end CunninghamChain.PairedRough
