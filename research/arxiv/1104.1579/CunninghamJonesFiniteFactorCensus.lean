import CunninghamJonesFiniteDyadicDegrees

/-! Counting the irreducible factors of the finite Jones polynomial by their binary blocks. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem count_finite_blocks {a j : ℕ} (jp : 0<j) :
    (normalizedFactors ((finiteModel (4*a+2) j).map embedTwo)).card=
      (normalizedFactors ((finiteModel (4*a+2) j).map PadicInt.toZMod)).toFinset.card := by
  let F := finiteModel (4*a+2) j
  let S := normalizedFactors (F.map embedTwo)
  let T := normalizedFactors (F.map PadicInt.toZMod)
  have sf := (squarefree_iff_nodup_normalizedFactors ((finite_monic (m:=4*a+2) jp).map _).ne_zero).mp
    (finite_local_squarefree (a:=a) jp)
  change S.card=T.toFinset.card
  rw [←Multiset.toFinset_card_of_nodup sf]
  have f (q : LocalPolynomial) (hq : q∈S.toFinset) :
      ∃! g : Binary, g∈T ∧ g∣blockReduction q :=
    finite_unique_residue jp (Multiset.mem_toFinset.mp hq)
  have g (b : Binary) (hb : b∈T.toFinset) :
      ∃! q : LocalPolynomial,q∈S ∧ b∣blockReduction q :=
    finite_exact_blocks jp (Multiset.mem_toFinset.mp hb)
  choose i hi iu using f
  choose k hk ku using g
  apply Finset.card_bij' i k (fun q hq => Multiset.mem_toFinset.mpr (hi q hq).1)
    (fun b hb => Multiset.mem_toFinset.mpr (hk b hb).1)
  · intro q hq
    exact (ku _ _ _ ⟨Multiset.mem_toFinset.mp hq,(hi q hq).2⟩).symm
  · intro b hb
    exact (iu _ _ _ ⟨Multiset.mem_toFinset.mp hb,(hk b hb).2⟩).symm

theorem finite_binary_support (a h d : ℕ) (odd : Odd d) :
    let S := (normalizedFactors (X^d-1:Binary)).toFinset
    (normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map PadicInt.toZMod)).toFinset=
      insert X (if h=0 then S.erase (X-1) else S) := by
  let T := normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map PadicInt.toZMod)
  ext b
  have wt := finite_binary_weights a h d odd b
  change T.count b + _ = _ at wt
  have distinct : (X:Binary)≠X-1 := by
    intro e
    have := congrArg (Polynomial.eval (0:ZMod 2)) e
    simp at this
  change b∈T.toFinset ↔ b∈insert X (if h=0 then (normalizedFactors (X^d-1:Binary)).toFinset.erase (X-1)
    else (normalizedFactors (X^d-1:Binary)).toFinset)
  rw [Multiset.mem_toFinset,←Multiset.count_pos,Finset.mem_insert]
  generalize hc : T.count b=v at wt ⊢
  by_cases z : h=0
  · rw [if_pos z,Finset.mem_erase,Multiset.mem_toFinset]
    rw [z,pow_zero,one_mul] at wt
    split_ifs at wt <;> simp_all
  · rw [if_neg z,Multiset.mem_toFinset]
    have two : 1 < 2^h := Nat.one_lt_pow z (by decide)
    generalize hp : 2^h = w at wt two
    clear hp hc
    split_ifs at wt <;> simp_all <;> omega

#print axioms count_finite_blocks
#print axioms finite_binary_support
end
end CunninghamChain.JonesFactorCounting
