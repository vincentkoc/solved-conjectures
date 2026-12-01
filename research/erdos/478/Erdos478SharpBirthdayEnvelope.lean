import Erdos478CollisionFreeSubsetCounts

/-! Extremal collision-free counts from the original image size.
Zeros pad the fiber list when only a lower bound on the deficit is known. -/
namespace Erdos478.BirthdayBounds
open Finset Polynomial
open scoped Polynomial
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (V : Finset α) (f : α → β)

theorem sharp_occupancy_bound (h : ℕ) (nonempty : V.Nonempty) :
    let m := (V.image f).card
    (collisionFree V f h).card≤
      (factor (V.card/m)^(m-V.card%m)*factor (V.card/m+1)^(V.card%m)).coeff h := by
  let B := V.image f
  have covers (x : α) (hx : x∈V) : f x∈B := mem_image_of_mem f hx
  obtain ⟨sz,sm⟩ := histogram_totals V f B covers
  have pos : 0<B.card := card_pos.mpr (nonempty.image f)
  rw [exact_sample_polynomial V f B covers]
  simpa only [sz,sm] using maximal_enumerator (histogram V f B) (sz ▸ pos) h

theorem pair_envelope (S : Multiset ℕ) {d : ℕ} (pos : 0<S.sum) (room : 2*d≤S.sum)
    (deficit : S.card+d≤S.sum) (h : ℕ) :
    (enumerator S).coeff h≤(factor 1^(S.sum-2*d)*factor 2^d).coeff h := by
  let m := S.sum-d
  let T := S+Multiset.replicate (m-S.card) 0
  have card : T.card=m := by simp only [T,Multiset.card_add,Multiset.card_replicate];dsimp [m];omega
  have sm : T.sum=S.sum := by simp [T]
  have eq : enumerator T=enumerator S := by simp [T,enumerator,factor]
  have mpos : 0<m := by dsimp [m];omega
  have hle := maximal_enumerator T (card ▸ mpos) h
  rw [eq,card,sm] at hle
  have total : S.sum=m+d := by dsimp [m];omega
  have md : d≤m := by dsimp [m];omega
  by_cases same : d=m
  · have two : S.sum=2*m := by omega
    have q : S.sum/m=2 := by rw [two,Nat.mul_div_cancel _ mpos]
    have r : S.sum%m=0 := by rw [two,Nat.mul_mod_left]
    simpa only [q,r,Nat.sub_zero,pow_zero,mul_one,same,show S.sum-2*m=0 by omega,pow_zero,one_mul] using hle
  · have lt : d<m := by omega
    have q : S.sum/m=1 := by rw [show S.sum=m*1+d by simpa using total,Nat.mul_add_div mpos,Nat.div_eq_of_lt lt]
    have r : S.sum%m=d := by rw [total,Nat.add_mod_left,Nat.mod_eq_of_lt lt]
    simpa only [q,r,show m-d=S.sum-2*d by dsimp [m];omega] using hle

theorem actual_pair_envelope {d : ℕ} (pos : 0<V.card) (room : 2*d≤V.card)
    (deficit : (V.image f).card+d≤V.card) (h : ℕ) :
    (collisionFree V f h).card≤(factor 1^(V.card-2*d)*factor 2^d).coeff h := by
  let B := V.image f
  have covers (x : α) (hx : x∈V) : f x∈B := mem_image_of_mem f hx
  obtain ⟨sz,sm⟩ := histogram_totals V f B covers
  rw [exact_sample_polynomial V f B covers]
  have hle := pair_envelope (histogram V f B) (d:=d) (sm ▸ pos) (sm ▸ room) (by simpa only [sz,sm] using deficit) h
  rwa [sm] at hle

#print axioms sharp_occupancy_bound
#print axioms pair_envelope
#print axioms actual_pair_envelope
end Erdos478.BirthdayBounds
