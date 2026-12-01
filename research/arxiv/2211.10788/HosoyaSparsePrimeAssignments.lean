import HosoyaDyadicPrimeBudgets
import Mathlib.Combinatorics.Hall.Finite

/-! Prime divisor assignments with bounded multiplicity on arbitrary sparse samples. -/

namespace Arxiv.«2211.10788».SparseFactors
open Finset Real FactorMass

theorem share_mono {S D : Finset ℕ} (sub : S⊆D) (n : ℕ) : share S n ≤ share D n := by
  unfold share logPart
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))) (log_natCast_nonneg n)

theorem full_share {u : ℕ} (hu : 1<u) : share u.primeFactors u = 1 := by
  have pos : 0<log (u:ℝ) := log_pos (by exact_mod_cast hu)
  unfold share logPart
  change (u.factorization.sum fun p t => (t:ℝ)*log p)/log u=1
  rw [← log_nat_eq_sum_factorization,div_self pos.ne']

/-- An absolute exception count, independent of how the bank or sites were selected. -/
theorem share_count {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f)
    {r d N : ℕ} (hd : 0<d) (hn : 0<N) (T S : Finset ℕ) (inside : T⊆Ico N (N+N))
    (θ : ℝ) (covered : ∀ t∈T, θ ≤ share S (f (r+d*t))) :
    θ*(T.card:ℝ) ≤ 16*(S.card:ℝ) := by
  have lower := sum_le_sum (s:=T) covered
  simp only [sum_const,nsmul_eq_mul] at lower
  exact (mul_comm θ _ ▸ lower).trans (dyadic_share_budget bounds hd hn T S inside)

/-- Each eligible divisor gets K labels. A lower bound on the logarithmic share
of the eligible set implies Hall's condition for the labelled divisors. -/
theorem labelled_assignment {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f)
    {r d N K : ℕ} (hd : 0<d) (hn : 0<N) (T : Finset ℕ) (inside : T⊆Ico N (N+N))
    (D : ℕ → Finset ℕ) {θ : ℝ} (pos : 0<θ) (slots : 16≤θ*(K:ℝ))
    (covers : ∀ t∈T, θ ≤ share (D t) (f (r+d*t))) :
    ∃ h : T → ℕ × Fin K, Function.Injective h ∧ ∀ t : T, (h t).1∈D t := by
  classical
  let sets (t : T) := (D t) ×ˢ (univ : Finset (Fin K))
  have hall (J : Finset T) : J.card ≤ (J.biUnion sets).card := by
    let U := J.image (fun t : T => (t:ℕ))
    let S := J.biUnion fun t => D t
    have sub : U⊆T := by
      intro i hi
      obtain ⟨t,_,rfl⟩ := mem_image.mp hi
      exact t.property
    have cov (i : ℕ) (hi : i∈U) : θ ≤ share S (f (r+d*i)) := by
      obtain ⟨t,hj,rfl⟩ := mem_image.mp hi
      exact (covers t t.property).trans (share_mono (S:=D t) (D:=S) (fun _ v => mem_biUnion.mpr ⟨t,hj,v⟩) _)
    have count := share_count bounds hd hn U S (sub.trans inside) θ cov
    have cardU : U.card = J.card := card_image_of_injective _ Subtype.val_injective
    rw [cardU] at count
    have realcap : (J.card:ℝ)≤(S.card:ℝ)*K := by
      apply le_of_mul_le_mul_left (a:=θ) _ pos
      calc
        _ ≤ 16*(S.card:ℝ) := count
        _ ≤ (θ*(K:ℝ))*S.card := mul_le_mul_of_nonneg_right slots (Nat.cast_nonneg _)
        _ = θ*((S.card:ℝ)*K) := by ring
    have seteq : J.biUnion sets = S ×ˢ (univ : Finset (Fin K)) := by
      ext z
      simp [sets,S]
    rw [seteq,card_product,card_univ,Fintype.card_fin]
    exact_mod_cast realcap
  obtain ⟨h,inj,eligible⟩ := (all_card_le_biUnion_card_iff_existsInjective' sets).mp hall
  exact ⟨h,inj,fun t => (mem_product.mp (eligible t)).1⟩

theorem value_large {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f) {n : ℕ} (hn : 0<n) :
    1<f n := by
  have low := bounds.lower n
  have two : 2≤2^n := (show 2^1=2 by decide) ▸ Nat.pow_le_pow_right (by decide : 0<2) hn
  by_contra! small
  have sq : f n^2≤1^2 := Nat.pow_le_pow_left small 2
  omega

/-- All sampled terms simultaneously receive a prime divisor; a given prime
is assigned to at most sixteen sites. -/
theorem prime_assignment {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f)
    {r d N : ℕ} (hd : 0<d) (hn : 0<N) (T : Finset ℕ) (inside : T⊆Ico N (N+N)) :
    ∃ h : T → ℕ, (∀ t, (h t).Prime ∧ h t ∣ f (r+d*t)) ∧
      ∀ p, (univ.filter fun t : T => h t=p).card≤16 := by
  classical
  obtain ⟨h,inj,member⟩ := labelled_assignment (K:=16) bounds hd hn T inside
    (fun t => (f (r+d*t)).primeFactors) (θ:=1) (by norm_num) (by norm_num) (by
      intro t ht
      have tp := hn.trans_le (mem_Ico.mp (inside ht)).1
      exact (full_share (value_large bounds ((Nat.mul_pos hd tp).trans_le (Nat.le_add_left ..)))).ge)
  refine ⟨fun t => (h t).1,fun t => ⟨Nat.prime_of_mem_primeFactors (member t),Nat.dvd_of_mem_primeFactors (member t)⟩,?_⟩
  intro p
  have cap := card_le_card_of_injOn (s:=univ.filter fun t : T => (h t).1=p)
    (t:=(univ : Finset (Fin 16))) (fun t => (h t).2) (fun _ _ => mem_univ _) (by
      intro i hi j hj eq
      exact inj (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq))
  simpa using cap

#print axioms share_mono
#print axioms full_share
#print axioms share_count
#print axioms labelled_assignment
#print axioms value_large
#print axioms prime_assignment

end Arxiv.«2211.10788».SparseFactors
