import ArtinPrimitiveResidueMoments

/-! Truncating the Euler product in the local primitive-root density. -/

set_option pp.fullNames true

open Finset
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

noncomputable def truncation (Q : Finset ℕ) (p : ℕ) : ℝ :=
  ∏ q ∈ Q, if q ∣ p-1 then 1-(q:ℝ)⁻¹ else 1

theorem product_loss {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∏ i ∈ s, (1-f i) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := hb j (mem_insert_of_mem hj)
    have h := ih hs
    have non := (hb i (mem_insert_self ..)).1
    have leone : ∏ j ∈ s, (1-f j) ≤ 1 :=
      prod_le_one (fun j hj => sub_nonneg.mpr (hs j hj).2) (fun j hj => by linarith [(hs j hj).1])
    rw [prod_insert hi,sum_insert hi]
    nlinarith only [h,mul_le_mul_of_nonneg_left leone non]

theorem truncate_mean {p : ℕ} (prime : p.Prime) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    0 ≤ truncation Q p - mean p ∧ truncation Q p - mean p ≤
      (p:ℝ)⁻¹ + ∑ q ∈ (p-1).primeFactors \ Q, (q:ℝ)⁻¹ := by
  classical
  let n := p-1
  have pn := prime.two_le
  have npos : 0 < n := by dsimp [n];omega
  have pp : (0:ℝ)<p := by exact_mod_cast prime.pos
  let f (q : ℕ) : ℝ := 1-(q:ℝ)⁻¹
  have interval {q : ℕ} (hq : q.Prime) : 0 ≤ (q:ℝ)⁻¹ ∧ (q:ℝ)⁻¹ ≤ 1 := by
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast hq.one_le)⟩
  have between {T : Finset ℕ} (h : ∀ q ∈ T, q.Prime) :
      0 ≤ ∏ q ∈ T, f q ∧ ∏ q ∈ T, f q ≤ 1 := by
    have nn (q) (hq : q ∈ T) : 0 ≤ f q := sub_nonneg.mpr (interval (h q hq)).2
    exact ⟨prod_nonneg nn,prod_le_one nn (fun q hq => by dsimp [f];linarith [(interval (h q hq)).1])⟩
  have fil : Q.filter (fun q => q ∣ p-1) = n.primeFactors ∩ Q := by
    ext q
    simp only [mem_filter,mem_inter,Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq,dv⟩;exact ⟨⟨hQ q hq,dv,npos.ne'⟩,hq⟩
    · rintro ⟨⟨_,dv,_⟩,hq⟩;exact ⟨hq,dv⟩
  have tr : truncation Q p = ∏ q ∈ n.primeFactors ∩ Q, f q := by
    unfold truncation
    rw [←prod_filter,fil]
  let R := ∏ q ∈ n.primeFactors ∩ Q, f q
  let B := ∏ q ∈ n.primeFactors \ Q, f q
  have full : ∏ q ∈ n.primeFactors, f q = R*B := by
    rw [←prod_inter_mul_prod_sdiff n.primeFactors Q f]
  have er : ((n.totient:ℝ)) = (n:ℝ) * (R*B) := by
    rw [←full];dsimp [f]
    simpa using congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors n)
  have ma : mean p = (1-(p:ℝ)⁻¹)*(R*B) := by
    change (n.totient:ℝ)/p = _
    rw [er,show (n:ℝ)=(p:ℝ)-1 by dsimp [n];rw [Nat.cast_sub (by omega),Nat.cast_one]]
    field_simp
  have rp := between (T:=n.primeFactors ∩ Q) (fun q h => Nat.prime_of_mem_primeFactors (mem_inter.mp h).1)
  have bp := between (T:=n.primeFactors \ Q) (fun q h => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1)
  change 0 ≤ R ∧ R ≤ 1 at rp
  change 0 ≤ B ∧ B ≤ 1 at bp
  have product := mul_le_one₀ rp.2 bp.1 bp.2
  have loss := product_loss (n.primeFactors \ Q) (fun q => (q:ℝ)⁻¹)
    (fun q h => interval (Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1))
  change 1-B ≤ _ at loss
  rw [ma,tr]
  change 0 ≤ R - _ ∧ R - _ ≤ _
  constructor
  · nlinarith only [mul_nonneg rp.1 (sub_nonneg.mpr bp.2),
      mul_nonneg (inv_nonneg.mpr pp.le) (mul_nonneg rp.1 bp.1)]
  · nlinarith only [mul_le_mul_of_nonneg_right rp.2 (sub_nonneg.mpr bp.2),loss,
      mul_le_mul_of_nonneg_left product (inv_nonneg.mpr pp.le)]

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.product_loss
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.truncate_mean

end ArtinPrimitiveRootsConjecture.TranslatedVariance
