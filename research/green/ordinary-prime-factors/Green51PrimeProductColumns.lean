import Green51LargestPrimeFactor
import Green51ExceptionalSemiprimeCounts

/-! # Counting extensions by the largest prime in disjoint integer columns -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Finset Green51PrimeTupleSpectra Green51FullDivisorSpectra Green51RootSizeSieve
open scoped Classical BigOperators

theorem product_injective {a b p q : ℕ} (pp : p.Prime) (qq : q.Prime)
    (small : a < p) (small' : b < q) (ap : 0<a) (bp : 0<b) (eq : a*p=b*q) : a=b ∧ p=q := by
  have dp : p ∣ b*q := eq ▸ dvd_mul_left p a
  have dq : q ∣ a*p := eq.symm ▸ dvd_mul_left q b
  have same : p=q := by
    rcases lt_trichotomy p q with pq|same|qp
    · rcases qq.dvd_mul.mp dq with da|d
      · have := Nat.le_of_dvd ap da; omega
      · exact ((Nat.prime_dvd_prime_iff_eq qq pp).mp d).symm
    · exact same
    · rcases pp.dvd_mul.mp dp with db|d
      · have := Nat.le_of_dvd bp db; omega
      · exact (Nat.prime_dvd_prime_iff_eq pp qq).mp d
  subst q
  exact ⟨Nat.eq_of_mul_eq_mul_right pp.pos eq,rfl⟩

theorem lower_columns (r X U : ℕ)
    (room : ∀ a ∈ eligible r U, 2*(testCutoff r*a) ≤ X/a) :
    (∑ a ∈ eligible r U, (primeInterval (X/a/2) (X/a)).card) ≤ (eligible (r+1) X).card := by
  let col := fun a => primeInterval (X/a/2) (X/a)
  let S := (eligible r U).sigma col
  have facts {z : Σ _ : ℕ, ℕ} (hz : z ∈ S) :
      Captures r z.1 ∧ 0<z.1 ∧ z.2.Prime ∧ z.1<z.2 ∧ z.2≤X/z.1 ∧ testCutoff r*z.1≤z.2 := by
    obtain ⟨am,pm⟩ := mem_sigma.mp hz
    have hit := (mem_filter.mp am).2
    have ap := Nat.pos_of_ne_zero (captured_square hit).1.ne_zero
    obtain ⟨pm,no⟩ := mem_sdiff.mp pm
    obtain ⟨ub,pr⟩ := Nat.mem_primesLE.mp pm
    have gt : X/z.1/2 < z.2 := lt_of_not_ge (fun low => no (Nat.mem_primesLE.mpr ⟨low,pr⟩))
    have fit := room _ am
    have cut : 1 ≤ testCutoff r := by unfold testCutoff; exact Nat.succ_le_of_lt (by positivity)
    have init := Nat.mul_le_mul_right z.1 cut
    exact ⟨hit,ap,pr,by omega,ub,by omega⟩
  have inc : S.card ≤ (eligible (r+1) X).card := by
    apply card_le_card_of_injOn (fun z => z.1*z.2)
    · intro z hz
      obtain ⟨hit,ap,pr,_,ub,fit⟩ := facts hz
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),stratum_step hit pr (by simpa [testCutoff,mul_assoc] using fit)⟩
      simpa [mul_comm] using (Nat.le_div_iff_mul_le ap).mp ub
    · intro z hz v hv eq
      obtain ⟨_,ap,pp,apg,_,_⟩ := facts hz
      obtain ⟨_,bp,qq,bpg,_,_⟩ := facts hv
      obtain ⟨aa,pq⟩ := product_injective pp qq apg bpg ap bp eq
      cases z; cases v; simp_all
  simpa [S,col] using inc

noncomputable def highPrimes (X Y a : ℕ) := (X/a).primesLE.filter (fun p => Y≤p)

theorem upper_columns (r X Y : ℕ) :
    (failed (r+1) X).card ≤ testCutoff r * (Y^r)^2 + Y^(r+1) + 1 +
      ∑ a ∈ (failed r X ∪ roughPrefix r X Y), (highPrimes X Y a).card := by
  let K := testCutoff r * (Y^r)^2 + Y^(r+1)
  let A := failed r X ∪ roughPrefix r X Y
  let S := A.sigma (highPrimes X Y)
  have inc : failed (r+1) X ⊆ range (K+1) ∪ S.image (fun z => z.1*z.2) := by
    intro k hk
    rcases large_factor_or_small hk with low|⟨a,p,_,pp,yp,ub,eq,member⟩
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le low))
    · exact mem_union_right _ (mem_image.mpr ⟨⟨a,p⟩,mem_sigma.mpr
        ⟨mem_union.mpr member,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨ub,pp⟩,yp⟩⟩,eq⟩)
  have h := (card_le_card inc).trans (card_union_le ..)
  have im := card_image_le (s:=S) (f:=fun z => z.1*z.2)
  rw [card_range] at h
  change _ ≤ K+1+_
  calc
    _ ≤ K+1+S.card := h.trans (Nat.add_le_add_left im _)
    _ = _ := by simp [S,A]

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.product_injective
#print axioms Green51OrdinaryPrimeSpectra.lower_columns
#print axioms Green51OrdinaryPrimeSpectra.highPrimes
#print axioms Green51OrdinaryPrimeSpectra.upper_columns
