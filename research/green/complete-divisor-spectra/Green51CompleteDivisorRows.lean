import Green51PrimeDivisorPairs

/-! # Adjoining a prime while realizing all divisors of an exact row size -/

open scoped Pointwise

namespace Green51FullDivisorSpectra

open Finset Green50Downsets Green51NestedRootSizes Green51MultiplicativeRootSizes Green51PossibleRootFibres
open scoped Classical Pointwise

def Full (r k : ℕ) : Prop :=
  ∃ (n : ℕ) (B : Finset (Cube n)) (u : Cube n), 2≤n ∧ 0∈B ∧ u≠0 ∧ B+B=univ.erase u ∧
    B.card=k ∧ 2^n≤2^(r+1)*k ∧ AllSplits B u

theorem prime_row {p : ℕ} (hp : p.Prime) (large : 10≤p) : Full 1 p := by
  obtain ⟨n,hn,room,B,u,sz,z,nz,hole⟩ := cube_examples (Or.inr (Or.inr large))
  have bound := B.card_le_univ
  simp only [Cube,Fintype.card_fun,Fintype.card_fin,ZMod.card] at bound
  have two : 2≤n := by
    by_contra! no
    obtain rfl : n=1 := by omega
    simp only [pow_one] at bound
    omega
  have one : Split B u 1 p := by
    refine ⟨{0},B,by simp,z,by simp,sz,by change (0 : Finset (Cube n))+B=B; exact zero_add _,?_⟩
    have zz : (0:Cube n)∈B+B := by simpa using add_mem_add z z
    have inc : ({0}:Finset (Cube n))⊆B+B := singleton_subset_iff.mpr zz
    simpa only [singleton_add_singleton,zero_add,union_eq_right.mpr inc] using hole
  refine ⟨n,B,u,two,z,nz,hole,sz,room,?_⟩
  intro a b prod
  rw [sz] at prod
  rcases (Nat.dvd_prime hp).mp (prod ▸ dvd_mul_right a b) with rfl|rfl
  · have eq : b=p := by simpa using prod
    exact eq ▸ one
  · have eq : b=1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using prod)
    exact eq ▸ swap_split one

theorem extend_exact {r k p : ℕ} (full : Full r k) (hp : p.Prime)
    (big : 32*(2^(r+1)*k)≤p) :
    ∃ (n : ℕ) (B : Finset (Cube n)) (u : Cube n), 2≤n ∧ 0∈B ∧ u≠0 ∧ B+B=univ.erase u ∧
      B.card=k*p ∧ 2^n≤2^(r+2)*(k*p) ∧ AllSplits B u ∧
      rootSizes B=readouts (k*p) ∧ (rootSizes B).card=k.divisors.card := by
  obtain ⟨n,B,u,hn,z,nz,hole,sz,room,all⟩ := full
  have kp : 0<k := sz ▸ card_pos.mpr ⟨0,z⟩
  have pow : 0<2^(r+1) := by positivity
  have le : k≤2^(r+1)*k := Nat.le_mul_of_pos_left _ pow
  have gt : k<p := by omega
  obtain ⟨N,T,v,hN,zt,nv,sq,card,space,lift⟩ := multiply_step hn
    ((Nat.mul_le_mul_left 32 room).trans big) z nz hole sz
  have complete : AllSplits T v := by
    intro a b eq
    rw [card] at eq
    rcases prime_pairs hp eq with ⟨c,old,side⟩|⟨c,old,side⟩
    · exact side ▸ (lift a c (all a c (old.trans sz.symm))).1
    · exact side ▸ (lift c b (all c b (old.trans sz.symm))).2
  have prev := realize_readouts nv sq (card_pos.mpr ⟨0,zt⟩) complete
  rw [card] at prev
  refine ⟨N,T,v,hN,zt,nv,sq,card,space.trans ?_,complete,prev,prev ▸ readout_count kp hp gt⟩
  calc
    2^n*(2*p) ≤ (2^(r+1)*k)*(2*p) := Nat.mul_le_mul_right _ room
    _ = 2^(r+2)*(k*p) := by rw [pow_succ _ (r+1)]; ring

end Green51FullDivisorSpectra

#print axioms Green51FullDivisorSpectra.Full
#print axioms Green51FullDivisorSpectra.prime_row
#print axioms Green51FullDivisorSpectra.extend_exact
