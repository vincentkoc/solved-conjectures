import CunninghamPrimeModulusIntersections

/-! Intersections of sieve classes after fixing a unit modulo an arbitrary W. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset BrunBlocks PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

def sample (x W : ℕ) (a : ZMod W) : Finset ℕ :=
  x.primesLE.filter fun p : ℕ => (p : ZMod W)=a

private theorem totient_product (T : Finset ℕ) (hp : ∀ q ∈ T, q.Prime) :
    (∏ q ∈ T,q).totient = ∏ q ∈ T,q.totient := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert p T out ih =>
    have prime := hp p (mem_insert_self ..)
    have rest (q) (h : q ∈ T) := hp q (mem_insert_of_mem h)
    have cp : p.Coprime (∏ q ∈ T,q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes prime (rest q h)).mpr (fun e => out (e ▸ h))
    rw [prod_insert out,prod_insert out,Nat.totient_mul cp,ih rest]

theorem sample_intersections (x W k : ℕ) (wp : 0<W) (a : ZMod W) (unit : IsUnit a)
    (T : Finset ℕ) (prime : ∀ q∈T, q.Prime) (away : ∀ q∈T, W.Coprime q)
    (B : (q : ℕ) → Finset (ZMod q)) (units : ∀ q∈T, ∀ b∈B q, IsUnit b)
    (width : ∀ q∈T,(B q).card ≤ k) :
    |(∑ n ∈ sample x W a, intersection T B n) -
      (x.primeCounting / (W.totient : ℝ)) * ∏ q∈T, ((B q).card : ℝ)/q.totient| ≤
        (k : ℝ)^T.card * E x (W*(∏ q∈T,q)) := by
  classical
  let m : Option T → ℕ := fun i => i.elim W Subtype.val
  let b : (i : Option T) → Finset (ZMod (m i))
    | none => {a}
    | some q => B q.val
  have pos (i : Option T) : 0 < m i := by
    cases i with
    | none => exact wp
    | some q => exact (prime q q.2).pos
  have pair : Pairwise (fun i j => (m i).Coprime (m j)) := by
    rintro ( _ | i ) ( _ | j ) ne
    · exact (ne rfl).elim
    · exact away j j.2
    · exact (away i i.2).symm
    · exact (Nat.coprime_primes (prime i i.2) (prime j j.2)).mpr
        (fun eq => ne (congrArg some (Subtype.ext eq)))
  have hu (i : Option T) : ∀ z∈b i, IsUnit z := by
    cases i with
    | none =>
      intro z hz
      change z ∈ ({a} : Finset (ZMod W)) at hz
      exact (mem_singleton.mp hz) ▸ unit
    | some q => exact units q q.2
  have dist := prime_system_count x m pos pair b hu
  have pm : (∏ i, m i)=W*∏ q∈T,q := by
    rw [Fintype.prod_option]
    change W * (∏ q : T, q.val) = _
    exact congrArg (W * ·) (Finset.prod_coe_sort T (fun q : ℕ => q))
  have size : (∏ i,((b i).card : ℝ))=∏ q∈T,((B q).card : ℝ) := by
    rw [Fintype.prod_option]
    change (({a} : Finset (ZMod W)).card : ℝ) * (∏ q : T, ((B q.val).card : ℝ)) = _
    rw [card_singleton, Nat.cast_one, one_mul, Finset.prod_coe_sort T (fun q => ((B q).card : ℝ))]
  have mem (n : ℕ) : (∀ i, (n : ZMod (m i)) ∈ b i) ↔ (n : ZMod W)=a ∧ ∀ q∈T,(n : ZMod q) ∈ B q := by
    rw [Option.forall]
    change ((n : ZMod W) ∈ ({a} : Finset (ZMod W)) ∧ ∀ q : T, (n : ZMod q.val) ∈ B q.val) ↔ _
    rw [mem_singleton, Subtype.forall]
  simp_rw [mem] at dist
  have cnt : ((x.primesLE.filter (fun n : ℕ => (n : ZMod W)=a ∧ ∀ q∈T,(n : ZMod q)∈B q)).card : ℝ) =
      ∑ n∈sample x W a, intersection T B n := by
    simp [sample, intersection, Finset.sum_boole, Finset.filter_filter]
  rw [cnt,pm,size,Nat.totient_mul (Nat.coprime_prod_right_iff.mpr away),totient_product T prime,
    Nat.cast_mul,Nat.cast_prod] at dist
  have bound : (∏ q∈T, ((B q).card : ℝ)) ≤ (k : ℝ)^T.card := by
    simpa using prod_le_prod (s:=T) (fun q _ => (Nat.cast_nonneg (α:=ℝ) (B q).card))
      (fun q h => (show ((B q).card : ℝ) ≤ k by exact_mod_cast width q h))
  have ep := E_nonneg x _ (Nat.mul_pos wp (prod_pos (fun q h => (prime q h).pos)))
  rw [prod_div_distrib]
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
    dist.trans (mul_le_mul_of_nonneg_right bound ep)

#print axioms sample_intersections
end
end CunninghamChain.PrimeModulusSieve
