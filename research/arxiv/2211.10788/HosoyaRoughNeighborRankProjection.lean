import HosoyaRoughUpperRankProjection
import LucasFibonacciCongruenceClosure

/-! Both Hosoya neighbors can be sieved with opposite residues for the same rank prime. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset CongruenceClosure

noncomputable def pairedBad (z Y R q : ℕ) : Finset (ZMod q) := by
  classical
  let U := upperBad z Y R q
  exact U ∪ U.image (fun x => -x)

theorem paired_bad_card (z Y R q : ℕ) :
    (pairedBad z Y R q).card ≤ 2*(rankCandidates z Y R q).card := by
  classical
  let U := upperBad z Y R q
  have bound : U.card ≤ (rankCandidates z Y R q).card := card_image_le
  exact (card_union_le ..).trans (by linarith only [bound,
    show (U.image (fun x => -x)).card≤U.card from card_image_le])

private theorem negative_rank_projection {z Y R p t : ℕ} [Fact p.Prime] (small : p<Y)
    (six : 6≤R) (level : z<R)
    (hit : (signed (-(↑(returnStep Y R*t:ℕ):ℤ)):ZMod p)=0) :
    ∃ q∈rankPrimes R Y, -(t:ZMod q)∈upperBad z Y R q := by
  let M := returnStep Y R
  let r := fibonacciStepRank p 1
  have hr : 0<r := (IndexDivisors.rank_properties p 1).1
  obtain ⟨T,Tp,fix⟩ := signed_forward_period p (-(↑(M*t:ℕ):ℤ))
  let u := t*(T*r)-t
  have hu : u+t=t*(T*r) := Nat.sub_add_cancel (Nat.le_mul_of_pos_right t (Nat.mul_pos Tp hr))
  have ui : (u:ℤ)+t=(t:ℤ)*(T*r) := by exact_mod_cast hu
  have mul : (M:ℤ)*u+(M:ℤ)*t=(M:ℤ)*t*T*r := by linear_combination (M:ℤ)*ui
  have cl : (↑(M*u:ℕ):ℤ) ≡ -(↑(M*t:ℕ):ℤ) [ZMOD (T:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((M:ℤ)*t*r),?_⟩
    push_cast
    linear_combination -mul
  have trans := fix (↑(M*u:ℕ):ℤ) (by omega) cl
  rw [signed_nat] at trans
  have natHit : p∣lucasFibonacciSum (M*u) :=
    (ZMod.natCast_eq_zero_iff ..).mp (by simpa only [Int.cast_natCast] using trans.trans hit)
  obtain ⟨q,mem,qr,res⟩ := upper_rank_projection small six level natHit
  have eq := congrArg (fun a : ℕ => (a:ZMod q)) hu
  push_cast at eq
  rw [(ZMod.natCast_eq_zero_iff ..).mpr qr,mul_zero,mul_zero] at eq
  have negq : (u:ZMod q)= -(t:ZMod q) := eq_neg_of_add_eq_zero_left eq
  exact ⟨q,mem,negq ▸ res⟩

/-- Divisibility of either neighbor forces a forbidden residue, including on the
reflected diagonal. This implication suffices for the lower sieve. -/
theorem either_hit_forces_residue {z Y R p t m : ℕ} [Fact p.Prime] (small : p<Y)
    (six : 6≤R) (level : z<R) (idx : returnStep Y R*t=m+2)
    (hit : p∣lucasFibonacciSum (m+2) ∨ p∣lowerNeighborAtAddTwo m) :
    ∃ q∈rankPrimes R Y, (t:ZMod q)∈pairedBad z Y R q := by
  classical
  rcases hit with upper|lower
  · obtain ⟨q,mem,_,bad⟩ := upper_rank_projection small six level (idx ▸ upper)
    exact ⟨q,mem,mem_union_left _ bad⟩
  · have negHit : (signed (-(↑(returnStep Y R*t:ℕ):ℤ)):ZMod p)=0 := by
      rw [idx,signed_lower]
      push_cast
      rw [(ZMod.natCast_eq_zero_iff ..).mpr lower,mul_zero]
    obtain ⟨q,mem,bad⟩ := negative_rank_projection small six level negHit
    exact ⟨q,mem,mem_union_right _ (mem_image.mpr ⟨_,bad,neg_neg _⟩)⟩

#print axioms paired_bad_card
#print axioms either_hit_forces_residue
end Arxiv.«2211.10788».NeighborRoughGaps
