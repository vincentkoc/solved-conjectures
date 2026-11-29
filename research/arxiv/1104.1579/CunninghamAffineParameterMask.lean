import CunninghamAffineMaskResultants

namespace CunninghamChain.AffineMask
open Finset

theorem affine_supported_mask {k : ℕ} {ι : Type*} [DecidableEq ι] (W : ℕ) (wp : 0<W)
    (a c : Fin k → ℕ) (F : Finset ι) (s t : ι → ℕ) (L : ℕ)
    (space : F.card+(k+1)*L≤W.primeFactors.card)
    (adm : ∀ p : ℕ, p.Prime → ∃ n, ∀ j, ¬p∣a j*n+c j)
    (valid : ∀ i∈F, 0<s i ∧ s i≤2^L ∧
      ∀ j, s i*c j≤2^L ∧ a j*t i≤2^L ∧ s i*c j≠a j*t i) :
    ∃ v : ℕ, (∀ j, (a j*v+c j).Coprime W) ∧
      ∀ n : ℕ, W<n → n ≡ v [MOD W] → ∀ i∈F, ¬(s i*n+t i).Prime := by
  classical
  obtain ⟨q,inj,good⟩ := GrowingDepth.distinct_choices W.primeFactors F
    (fun i => bad a c (s i) (t i)) ((k+1)*L) space
    (fun i hi => bad_card a c (valid i hi).1 (valid i hi).2.1 (valid i hi).2.2)
  have loc (p : ℕ) (hp : p∈W.primeFactors) : ∃ r : ℕ, (∀ j, ¬p∣a j*r+c j) ∧
      ∀ i∈F, q i=p → p∣s i*r+t i := by
    have pp := Nat.prime_of_mem_primeFactors hp
    by_cases hit : ∃ i∈F, q i=p
    · obtain ⟨i,hi,rfl⟩ := hit
      obtain ⟨r,dvd,safe⟩ := root_away a c pp (valid i hi).1
        (fun j => ((valid i hi).2.2 j).2.2) (good i hi).2
      exact ⟨r,safe,fun i' hi' eq => inj hi' hi eq ▸ dvd⟩
    · obtain ⟨r,safe⟩ := adm p pp
      exact ⟨r,safe,fun i hi eq => False.elim (hit ⟨i,hi,eq⟩)⟩
  let r (p : ℕ) := if h : p∈W.primeFactors then (loc p h).choose else 0
  have hr (p : ℕ) (hp : p∈W.primeFactors) :
      (∀ j, ¬p∣a j*r p+c j) ∧ ∀ i∈F, q i=p → p∣s i*r p+t i := by
    simpa only [r,dif_pos hp] using (loc p hp).choose_spec
  let v := Nat.chineseRemainderOfFinset r id W.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp l hl ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hl)).mpr ne)
  refine ⟨v.val,?_,?_⟩
  · intro j
    by_contra bad
    obtain ⟨p,pp,ph,pw⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have pm := Nat.mem_primeFactors.mpr ⟨pp,pw,wp.ne'⟩
    exact (hr p pm).1 j ((((v.property p pm).mul_left (a j)).add_right (c j)).dvd_iff (dvd_refl p) |>.mp ph)
  · intro x high same i hi prime
    obtain ⟨pp,pw,_⟩ := Nat.mem_primeFactors.mp (good i hi).1
    have eq := (same.of_dvd pw).trans (v.property (q i) (good i hi).1)
    have divides := (((eq.mul_left (s i)).add_right (t i)).dvd_iff (dvd_refl _)).mpr
      ((hr (q i) (good i hi).1).2 i hi rfl)
    have hit := (Nat.prime_dvd_prime_iff_eq pp prime).mp divides
    have le := Nat.le_of_dvd wp pw
    have bot := Nat.le_mul_of_pos_left x (valid i hi).1
    omega

#print axioms affine_supported_mask
end CunninghamChain.AffineMask
