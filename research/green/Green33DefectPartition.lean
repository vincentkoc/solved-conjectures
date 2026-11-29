import Green33AbelianDefectCounts
import Green33DefectResidues
import Green33ReducedResidueCount
import Green33PrimeDensitySieve

/-! At fixed defect, partition eligible cardinalities by selected prime
divisors of the group order, then sieve the remaining square gaps. -/
namespace Green33AbelianDefect
open Finset Green33OrderSieve Green33ReflectionRigidity
open scoped Classical

def splitPrime (H p:ℕ):Prop:=p.Prime ∧ p≡1 [MOD splitMod H]

def occurs (H k:ℕ):Prop:=∃ q,witness H k q

noncomputable def count (H K:ℕ):ℕ:=((range K).filter (occurs H)).card

private theorem splitting_odd {H p:ℕ} (h:splitPrime H p):Odd p := by
  exact Nat.odd_iff.mpr (h.2.of_dvd (dvd_trans (by decide : 2∣8) (dvd_mul_right ..)))

private theorem witness_order {H k q:ℕ} (w:witness H k q) :
    2*q≤k^2+2 ∧ k^2≤2*q+H := by
  obtain ⟨G,g,f,d,A,full,hk,order,lim⟩:=w
  have bound:=order_bound A full
  rw [hk,order] at bound
  exact ⟨bound,lim⟩

private def avoids (S:Finset ℕ) (j k:ℕ):Prop:=
  ∀ p∈S,(k:ZMod p)^2+2≠(j:ZMod p)

private theorem gap_count (H:ℕ) (S:Finset ℕ) (ok:∀ p∈S,splitPrime H p)
    (j K:ℕ) (le:j≤H+2) :
    ((range K).filter (avoids S j)).card≤(K/period S+1)*(period S).totient := by
  classical
  have root (p:ℕ) (hp:p∈S):∃ n:ℕ,((n:ℕ):ZMod p)^2=(j:ZMod p)-2 := by
    haveI:NeZero p:=⟨(ok p hp).1.ne_zero⟩
    obtain ⟨a,ha⟩:=bounded_roots (ok p hp).1 (ok p hp).2 j le
    exact ⟨a.val,by rw [ZMod.natCast_zmod_val,pow_two];exact ha.symm⟩
  let v (p:ℕ):ℕ:=if hp:p∈S then (root p hp).choose else 0
  have vr (p:ℕ) (hp:p∈S):((v p:ℕ):ZMod p)^2=(j:ZMod p)-2 := by
    dsimp only [v];rw [dif_pos hp];exact (root p hp).choose_spec
  obtain ⟨b,shift⟩:=coprime_shift S (fun p hp=>(ok p hp).1) v (avoids S j) (by
    intro m avoid p hp eq
    apply avoid p hp
    rw [eq,neg_sq,vr p hp];ring)
  exact shifted_count _ _ b (prod_pos (fun p hp=>(ok p hp).1.pos)) _ shift

/-- The finite sieve allows all finite abelian groups simultaneously. -/
theorem partition (H K:ℕ) (S:Finset ℕ) (ok:∀ p∈S,splitPrime H p) :
    count H K≤(∑ p∈S,atPrimeCount H p K)+
      (H+3)*((K/period S+1)*(period S).totient) := by
  classical
  let hit (p:ℕ):=(range K).filter (occursAt H p)
  let missed (j:ℕ):=(range K).filter (avoids S j)
  have sub:(range K).filter (occurs H)⊆S.biUnion hit∪(range (H+3)).biUnion missed := by
    intro k hk
    obtain ⟨idx,q,w⟩:=mem_filter.mp hk
    by_cases h:∃ p∈S,p∣q
    · obtain ⟨p,hp,dv⟩:=h
      exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨idx,q,w,dv⟩⟩)
    · obtain ⟨upper,lower⟩:=witness_order w
      let j:=k^2+2-2*q
      have eq:k^2+2=2*q+j := by dsimp only [j];omega
      refine mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),
        mem_filter.mpr ⟨idx,?_⟩⟩)
      intro p hp bad
      have z:((2*q:ℕ):ZMod p)=0 := by
        have equality:(k:ZMod p)^2+2=2*(q:ZMod p)+j := by exact_mod_cast congrArg (Nat.cast : ℕ→ZMod p) eq
        push_cast;rw [bad] at equality
        linear_combination -equality
      rcases (ok p hp).1.dvd_mul.mp ((ZMod.natCast_eq_zero_iff ..).mp z) with two|div
      · have same:p=2:=((Nat.dvd_prime Nat.prime_two).mp two).resolve_left (ok p hp).1.ne_one
        exact (by decide : ¬Odd 2) (same ▸ splitting_odd (ok p hp))
      · exact h ⟨p,hp,div⟩
  have bulk:((range (H+3)).biUnion missed).card≤(H+3)*((K/period S+1)*(period S).totient) := by
    apply (card_biUnion_le ..).trans
    have one (j:ℕ) (hj:j∈range (H+3)):=gap_count H S ok j K (by have:=mem_range.mp hj;omega)
    simpa [missed] using sum_le_sum one
  exact (card_le_card sub).trans ((card_union_le ..).trans (add_le_add (card_biUnion_le ..) bulk))

#print axioms partition
end Green33AbelianDefect
