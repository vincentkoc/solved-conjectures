import Green33TilingBalancedLayers

/-! Ordinary cyclic bases at orders twice a square. The equality budget
fails for every root above two having at most two distinct prime factors. -/
namespace Green33TilingObstruction
open Finset
open scoped Classical Pointwise

private theorem prime_pair (m:ℕ) (large:2< m) (few:m.primeFactors.card≤2) :
    ∃ p q,p.Prime ∧ q.Prime ∧ p∣m ∧ q∣m ∧ ∀ r,r.Prime → r∣m → r=p ∨ r=q := by
  obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd (show m≠1 by omega)
  have hp:p∈m.primeFactors:=Nat.mem_primeFactors.mpr ⟨pp,pd,by omega⟩
  by_cases ex:∃ q∈m.primeFactors,q≠p
  · obtain ⟨q,hq,qp⟩:=ex
    refine ⟨p,q,pp,Nat.prime_of_mem_primeFactors hq,pd,Nat.dvd_of_mem_primeFactors hq,?_⟩
    intro r hr rd
    by_contra! distinct
    have mem:r∈m.primeFactors:=Nat.mem_primeFactors.mpr ⟨hr,rd,by omega⟩
    have inc:({p,q,r}:Finset ℕ)⊆m.primeFactors:=by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact hp
      · exact hq
      exact mem
    have small:({p,q,r}:Finset ℕ).card≤2:=(card_le_card inc).trans few
    simp [Ne.symm qp,Ne.symm distinct.1,Ne.symm distinct.2] at small
  refine ⟨p,p,pp,pp,pd,pd,fun r hr rd=>Or.inl ?_⟩
  by_contra ne
  exact ex ⟨r,Nat.mem_primeFactors.mpr ⟨hr,rd,by omega⟩,ne⟩

/-- For every m ≥ 3 with at most two prime divisors, a full ordinary
basis in the cyclic group of order 2m² has at least 2m+1 elements. -/
theorem even_square_minimum (m:ℕ) [NeZero m] (large:2< m) (few:m.primeFactors.card≤2)
    (D:Finset (ZMod (2*m^2))) (full:D+D=univ) : 2*m+1≤D.card := by
  by_contra! small
  obtain ⟨A,B,ac,bc,tile,cover⟩:=balanced_layers m (by omega) D full (by omega)
  obtain ⟨p,q,pp,pq,pd,qd,support⟩:=prime_pair m large few
  have hd (r:ℕ) (div:r∣m):r∣m^2:=div.trans (dvd_pow_self _ (by decide : 2≠0))
  have cap:=two_prime_endpoint (N:=m^2) (by nlinarith only [large]) pp pq (hd _ pd) (hd _ qd)
    (fun r hr rd=>support r hr (hr.dvd_of_dvd_pow rd)) A B tile (ac.trans bc.symm) 0 1 cover
  omega

/-- The one extra label costs at least 4m+1 in the squared budget. -/
theorem even_square_deficit (m:ℕ) [NeZero m] (large:2< m) (few:m.primeFactors.card≤2)
    (D:Finset (ZMod (2*m^2))) (full:D+D=univ) : 2*(2*m^2)+(4*m+1)≤D.card^2 := by
  have h:=Nat.pow_le_pow_left (even_square_minimum m large few D full) 2
  nlinarith only [h]

theorem small_sharp :
    (∃ A:Finset (ZMod 2), A.card=2 ∧ A+A=univ) ∧
    (∃ A:Finset (ZMod 8), A.card=4 ∧ A+A=univ) := by
  constructor
  · exact ⟨univ,by decide,by decide⟩
  exact ⟨{0,1,3,4},by decide,by decide⟩

#print axioms even_square_minimum
#print axioms even_square_deficit
#print axioms small_sharp
end Green33TilingObstruction
