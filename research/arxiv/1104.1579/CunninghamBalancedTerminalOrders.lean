import CunninghamPrescribedTerminalPrimes

/-! Multiplicative orders of four classify all possible terminal primes at gap two and equal lengths. -/
namespace CunninghamChain.PairedRough
open Finset

private def scaled (q : ℕ) (x : ZMod q) (i : ℕ) := (2:ZMod q)^i*(x+1)

private theorem balanced_avoids (q k : ℕ) [Fact q.Prime] (x : ZMod q) :
    avoids 2 k k q x ↔ ∀ i<k, (scaled q x i)^2≠1 := by
  have shift : x+(2:ℕ)-1=x+1 := by push_cast; ring
  simp only [avoids,shift,scaled,ne_eq,sq_eq_one_iff,not_or]
  constructor
  · exact fun a i hi => ⟨a.1 i hi,a.2 i hi⟩
  · exact fun a => ⟨fun i hi => (a i hi).1,fun i hi => (a i hi).2⟩

private theorem balanced_prefix_order {q k : ℕ} (hp : q.Prime) (odd : q≠2) (x : ZMod q)
    (atEnd : (scaled q x k)^2=1) :
    avoids 2 k k q x ↔ k<orderOf (4:ZMod q) := by
  let : Fact q.Prime := ⟨hp⟩
  have two : (2:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr
    ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr odd)
  have four : (4:ZMod q) = (2:ZMod q)^2 := by norm_num
  have positive : 0 < orderOf (4:ZMod q) := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q-1,by have := hp.two_le; omega,ZMod.pow_card_sub_one_eq_one (four ▸ pow_ne_zero 2 two)⟩)
  have complement (i d : ℕ) (sum : i+d=k) :
      (scaled q x i)^2=1 ↔ (4:ZMod q)^d=1 := by
    have dth : (4:ZMod q)^d=((2:ZMod q)^d)^2 := by rw [four, ←pow_mul, Nat.mul_comm 2 d, pow_mul]
    have product : (4:ZMod q)^d*(scaled q x i)^2=1 := by
      simpa only [scaled,←sum,pow_add,mul_pow,dth,mul_assoc,mul_comm,mul_left_comm] using atEnd
    constructor
    · intro eq; simpa only [eq,mul_one] using product
    · intro eq; simpa only [eq,one_mul] using product
  rw [balanced_avoids]
  constructor
  · intro clear
    by_contra! le
    let d := orderOf (4:ZMod q)
    have h : k-d<k := by dsimp [d]; omega
    exact clear (k-d) h ((complement (k-d) d (Nat.sub_add_cancel le)).mpr (pow_orderOf_eq_one _))
  · intro bigger i hi bad
    have eq := (complement i (k-i) (by omega)).mp bad
    have le := Nat.le_of_dvd (by omega : 0<k-i) (orderOf_dvd_of_pow_eq_one eq)
    omega

private lemma balanced_terminals (q k : ℕ) (x : ZMod q) :
    terminalResidue 2 k k q true x = scaled q x k-1 ∧
      terminalResidue 2 k k q false x = scaled q x k+1 := by
  constructor
  · exact residue_site q 2 true k x
  · change residue q (2^k) (base 2 false k) x=_
    rw [residue_site]
    simp only [Bool.false_eq_true,if_false,scaled,Nat.cast_ofNat]
    ring

/-- At gap two, an odd prime can be assigned to either end of equal prefixes
of length k exactly when four has multiplicative order greater than k. -/
theorem balanced_terminal_iff {q k : ℕ} (hp : q.Prime) (hk : 0<k) (b : Bool) :
    terminalCongruences 2 k k q b ↔ q≠2 ∧ k<orderOf (4:ZMod q) := by
  constructor
  · intro congruences
    have odd := congruences.1
    obtain ⟨x,safe,hit,_⟩ := (terminal_root_iff hk hk hp b).mpr congruences
    obtain ⟨plus,minus⟩ := balanced_terminals q k x
    have atEnd : (scaled q x k)^2=1 := by
      cases b
      · rw [minus] at hit
        rw [eq_neg_of_add_eq_zero_left hit]
        ring
      · rw [plus] at hit
        rw [sub_eq_zero.mp hit]
        ring
    exact ⟨odd,(balanced_prefix_order hp odd x atEnd).mp safe⟩
  · rintro ⟨odd,order⟩
    let : Fact q.Prime := ⟨hp⟩
    have two : (2:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr odd)
    have nz := pow_ne_zero k two
    have root (v : ZMod q) : ∃ x : ZMod q, scaled q x k=v := by
      refine ⟨v/(2:ZMod q)^k-1,?_⟩
      unfold scaled
      field_simp
      ring
    apply (terminal_root_iff hk hk hp b).mp
    cases b
    · obtain ⟨x,hx⟩ := root (-1)
      obtain ⟨plus,minus⟩ := balanced_terminals q k x
      have atEnd : (scaled q x k)^2=1 := by rw [hx]; ring
      refine ⟨x,(balanced_prefix_order hp odd x atEnd).mpr order,?_,?_⟩
      · rw [minus,hx]; ring
      · change terminalResidue 2 k k q true x≠0
        rw [plus,hx,show (-1:ZMod q)-1= -2 by ring]
        exact neg_ne_zero.mpr two
    · obtain ⟨x,hx⟩ := root 1
      obtain ⟨plus,minus⟩ := balanced_terminals q k x
      have atEnd : (scaled q x k)^2=1 := by rw [hx]; ring
      refine ⟨x,(balanced_prefix_order hp odd x atEnd).mpr order,?_,?_⟩
      · rw [plus,hx]; ring
      · change terminalResidue 2 k k q false x≠0
        rw [minus,hx,show (1:ZMod q)+1=2 by ring]
        exact two

#print axioms balanced_terminal_iff
private theorem gap_two_local (k : ℕ) : localTest 2 k k := by
  intro q hq
  let : Fact q.Prime := ⟨Nat.prime_of_mem_primesLE hq⟩
  refine ⟨-1,?_⟩
  have zero : (-1:ZMod q)+2-1=0 := by ring
  simp [avoids,zero]

/-- At gap two and equal lengths, all prefix and assigned-prime residue tests
reduce to disjointness, oddness and one order inequality per assigned prime. -/
theorem balanced_assigned_local_iff {k : ℕ} (hk : 0<k) {U V : Finset ℕ}
    (primes : ∀ q∈U∪V, q.Prime) :
    assignedLocalTest 2 k k U V ↔
      Disjoint U V ∧ ∀ q∈U∪V, q≠2 ∧ k<orderOf (4:ZMod q) := by
  rw [assignedLocalTest_iff_congruences hk hk primes,and_iff_right (gap_two_local k)]
  constructor
  · rintro ⟨disj,u,v⟩
    refine ⟨disj,fun q hq => ?_⟩
    have hp := primes q hq
    rcases mem_union.mp hq with hu|hv
    · exact (balanced_terminal_iff hp hk true).mp (u q hu)
    · exact (balanced_terminal_iff hp hk false).mp (v q hv)
  · rintro ⟨disj,orders⟩
    exact ⟨disj,fun q hq => (balanced_terminal_iff (primes q (mem_union_left V hq)) hk true).mpr
      (orders q (mem_union_left V hq)),
      fun q hq => (balanced_terminal_iff (primes q (mem_union_right U hq)) hk false).mpr
        (orders q (mem_union_right U hq))⟩

#print axioms balanced_assigned_local_iff
end CunninghamChain.PairedRough
