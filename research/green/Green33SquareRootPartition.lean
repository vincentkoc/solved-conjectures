import Green33PrimeRootDensity
import Green33QuarticSievePeriods
import Green33DefectPartition

/-! Partition square roots by one fixed signed gap and apply the quartic
sieve on root indices whose group orders avoid the selected primes. -/
namespace Green33SquareRootSieve
open Finset Green33OrderSieve Green33AbelianDefect Green33ReflectionRigidity
open scoped Classical

def gapAtRoot (H a j v:ℕ):Prop:=∃ q,witness H (a*v^2) q ∧ a^2*v^4+2=2*q+j
noncomputable def gapRootCount (H a j V b₀:ℕ):ℕ:=((range V).filter (fun u=>gapAtRoot H a j (u+b₀))).card
noncomputable def rootCount (H a V b₀:ℕ):ℕ:=((range V).filter fun v=>occurs H (a*(v+b₀)^2)).card

/-- Separate the orders divisible by a selected prime from the surviving
shifted coprime classes, at a fixed gap j−2. -/
theorem gap_partition (H a j V b₀:ℕ) (S:Finset ℕ) (ok:∀ p∈S,quarticPrime a j p) :
    gapRootCount H a j V b₀ ≤ (∑ p∈S,rootPrimeCount H a p V b₀)+(V/period S+1)*(period S).totient := by
  classical
  let v (p:ℕ):ℕ:=if hp:p∈S then ((ok p hp).2.2.choose).val else 0
  have root (p:ℕ) (hp:p∈S):(a:ZMod p)^2*((v p:ℕ):ZMod p)^4+2=j := by
    letI:NeZero p:=⟨(ok p hp).1.ne_zero⟩
    dsimp only [v];rw [dif_pos hp,ZMod.natCast_zmod_val];exact (ok p hp).2.2.choose_spec
  let keep (u:ℕ):Prop:=∀ p∈S,(a:ZMod p)^2*(u:ZMod p)^4+2≠j
  obtain ⟨b,shift⟩:=coprime_shift S (fun p hp=>(ok p hp).1) v keep (by
    intro u good p hp eq
    apply good p hp
    rw [eq,show (-(v p:ZMod p))^4=(v p:ZMod p)^4 by ring]
    exact root p hp)
  have remaining:=shifted_count _ V (b₀+b) (prod_pos (fun p hp=>(ok p hp).1.pos)) (fun u=>keep (u+b₀))
    (fun u good=>by simpa only [period,←Nat.add_assoc] using shift (u+b₀) good)
  let hit (p:ℕ):=(range V).filter (fun u=>occursAt H p (a*(u+b₀)^2))
  have sub:(range V).filter (fun u=>gapAtRoot H a j (u+b₀)) ⊆ S.biUnion hit∪(range V).filter (fun u=>keep (u+b₀)) := by
    intro u hu
    obtain ⟨idx,q,w,eq⟩:=mem_filter.mp hu
    by_cases used:∃ p∈S,p∣q
    · obtain ⟨p,hp,dv⟩:=used
      exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨idx,q,w,dv⟩⟩)
    apply mem_union_right _ (mem_filter.mpr ⟨idx,?_⟩)
    intro p hp bad
    have cast:(a:ZMod p)^2*((u+b₀:ℕ):ZMod p)^4+2=2*(q:ZMod p)+j:=by exact_mod_cast congrArg (Nat.cast : ℕ→ZMod p) eq
    rw [bad] at cast
    have zero:((2*q:ℕ):ZMod p)=0 := by push_cast;linear_combination -cast
    rcases (ok p hp).1.dvd_mul.mp ((ZMod.natCast_eq_zero_iff ..).mp zero) with two|div
    · have same:p=2:=((Nat.dvd_prime Nat.prime_two).mp two).resolve_left (ok p hp).1.ne_one
      exact (by decide : ¬Odd 2) (same ▸ (ok p hp).2.1)
    · exact used ⟨p,hp,div⟩
  exact (card_le_card sub).trans ((card_union_le ..).trans (add_le_add (card_biUnion_le ..) remaining))

theorem all_gaps (H a V b₀:ℕ) : rootCount H a V b₀ ≤ ∑ j∈range (H+3),gapRootCount H a j V b₀ := by
  classical
  let miss (j:ℕ):=(range V).filter (fun u=>gapAtRoot H a j (u+b₀))
  have sub:(range V).filter (fun v=>occurs H (a*(v+b₀)^2))⊆(range (H+3)).biUnion miss := by
    intro v hv
    obtain ⟨idx,q,w⟩:=mem_filter.mp hv
    obtain ⟨G,g,f,d,A,full,size,order,lower⟩:=w
    have upper:=order_bound A full
    rw [size,order] at upper
    rw [show (a*(v+b₀)^2)^2=a^2*(v+b₀)^4 by ring] at upper lower
    let j:=a^2*(v+b₀)^4+2-2*q
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by dsimp [j];omega),mem_filter.mpr ⟨idx,q,?_,?_⟩⟩
    · exact ⟨G,g,f,d,A,full,size,order,by rwa [show (a*(v+b₀)^2)^2=a^2*(v+b₀)^4 by ring]⟩
    · dsimp [j];omega
  exact (card_le_card sub).trans (card_biUnion_le ..)

#print axioms gap_partition
#print axioms all_gaps
end Green33SquareRootSieve
