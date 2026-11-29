import CunninghamGrowingAffineRoots

/-! Choose a presieve residue modulo W using its available prime factors.
Each unwanted affine form gets a distinct divisor of W. -/
namespace CunninghamChain.GrowingDepth
open Finset

theorem supported_mask {ι : Type*} [DecidableEq ι] (W : ℕ) (wp : 0<W)
    (A : Finset ℕ) (F : Finset ι) (a c : ι→ℕ) (t : ℕ)
    (budget : F.card+(A.card+1)*t ≤ W.primeFactors.card)
    (adm : ∀ p : ℕ, p.Prime → ∃ r, ∀ j∈A, ¬p∣r+j)
    (valid : ∀ i∈F, 0<a i ∧ a i≤2^t ∧ c i≤2^t ∧
      ∀ j∈A, a i*j≤2^t ∧ a i*j≠c i) :
    ∃ v : ℕ, (∀ j∈A, (v+j).Coprime W) ∧
      ∀ x : ℕ, W<x → x ≡ v [MOD W] → ∀ i∈F, ¬(a i*x+c i).Prime := by
  classical
  obtain ⟨q,inj,good⟩ := distinct_choices W.primeFactors F (fun i => badPrimes A (a i) (c i))
    ((A.card+1)*t) budget (fun i hi => bad_card (valid i hi).1 (valid i hi).2.1
      (valid i hi).2.2.1 (fun j hj => ((valid i hi).2.2.2 j hj).1)
      (fun j hj => ((valid i hi).2.2.2 j hj).2))
  have loc (p : ℕ) (hp : p∈W.primeFactors) : ∃ r : ℕ, (∀ j∈A, ¬p∣r+j) ∧
      ∀ i∈F, q i=p → p∣a i*r+c i := by
    have pp := Nat.prime_of_mem_primeFactors hp
    by_cases hit : ∃ i∈F, q i=p
    · obtain ⟨i,hi,rfl⟩ := hit
      obtain ⟨r,dvd,safe⟩ := root_away pp (valid i hi).1
        (fun j hj => ((valid i hi).2.2.2 j hj).2) (good i hi).2
      exact ⟨r,safe,fun i' hi' eq => inj hi' hi eq ▸ dvd⟩
    · obtain ⟨r,safe⟩ := adm p pp
      exact ⟨r,safe,fun i hi eq => False.elim (hit ⟨i,hi,eq⟩)⟩
  let r (p : ℕ) := if h : p∈W.primeFactors then (loc p h).choose else 0
  have hr (p : ℕ) (hp : p∈W.primeFactors) :
      (∀ j∈A, ¬p∣r p+j) ∧ ∀ i∈F, q i=p → p∣a i*r p+c i := by
    simpa only [r,dif_pos hp] using (loc p hp).choose_spec
  let v := Nat.chineseRemainderOfFinset r id W.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp l hl ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hl)).mpr ne)
  refine ⟨v.val,?_,?_⟩
  · intro j hj
    by_contra bad
    obtain ⟨p,pp,ph,pw⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have pm := Nat.mem_primeFactors.mpr ⟨pp,pw,wp.ne'⟩
    exact (hr p pm).1 j hj (((v.property p pm).add_right j).dvd_iff (dvd_refl p) |>.mp ph)
  · intro x high same i hi prime
    obtain ⟨pp,pw,_⟩ := Nat.mem_primeFactors.mp (good i hi).1
    have eq := (same.of_dvd pw).trans (v.property (q i) (good i hi).1)
    have divides := (((eq.mul_left (a i)).add_right (c i)).dvd_iff (dvd_refl _)).mpr
      ((hr (q i) (good i hi).1).2 i hi rfl)
    have hit := (Nat.prime_dvd_prime_iff_eq pp prime).mp divides
    have le := Nat.le_of_dvd wp pw
    have bot := Nat.le_mul_of_pos_left x (valid i hi).1
    omega

#print axioms supported_mask
end CunninghamChain.GrowingDepth
