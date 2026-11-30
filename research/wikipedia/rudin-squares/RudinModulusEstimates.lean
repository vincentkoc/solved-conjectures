import RudinPrimitiveRootCounts
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.Basic

/-! Uniform subpower growth of primitive square-root multiplicities. -/
noncomputable section
open Finset
namespace RudinsConjecture.ResidueBounds

theorem prime_power_four {p a : ℕ} (hp : p.Prime) (k : ℕ) (ha : a.Coprime (p^k)) :
    (roots (p^k) a).card ≤ 4 := by
  by_cases h : p=2
  · subst p
    by_cases hk : 3 ≤ k
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact dyadic_large _ ha
    · apply (dyadic_totient ha).trans
      interval_cases k <;> decide
  · exact (odd_prime_power hp h k ha).trans (by decide)

private def small (q D : ℕ) := q.primeFactors.filter (· < D)

private theorem local_product (q e : ℕ) {a : ℕ} (cop : a.Coprime q) :
    (roots q a).card ^ e ≤ q * (4^e)^(small q (4^e)).card ∨ q=0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => exact Or.inr rfl
  | one =>
    left
    have b : (roots 1 a).card ≤ 1 := by
      simpa [roots] using Finset.card_le_card (Finset.filter_subset (fun r => r^2 ≡ a [MOD 1]) (range 1))
    simpa [small] using Nat.pow_le_pow_left b e
  | prime_pow p k hp hk =>
    left
    have four := Nat.pow_le_pow_left (prime_power_four hp k cop) e
    have pp := Nat.le_self_pow hk.ne' p
    by_cases sm : p < 4^e
    · simp only [small,Nat.primeFactors_prime_pow hk.ne' hp,Finset.filter_singleton,if_pos sm,
        card_singleton,pow_one]
      exact four.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos k))
    · simp only [small,Nat.primeFactors_prime_pow hk.ne' hp,Finset.filter_singleton,if_neg sm,
        card_empty,pow_zero,mul_one]
      exact four.trans ((le_of_not_gt sm).trans pp)
  | coprime u v hu hv h ih jh =>
    left
    have bu := (ih (Nat.coprime_mul_iff_right.mp cop).1).resolve_right (by omega)
    have bv := (jh (Nat.coprime_mul_iff_right.mp cop).2).resolve_right (by omega)
    have union : (small (u*v) (4^e)).card=(small u (4^e)).card+(small v (4^e)).card := by
      unfold small
      rw [Nat.primeFactors_mul (by omega) (by omega),Finset.filter_union,Finset.card_union_of_disjoint]
      exact h.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc
      _ ≤ ((roots u a).card*(roots v a).card)^e :=
        Nat.pow_le_pow_left (roots_mul_le (by omega) (by omega) h a) e
      _ = _ := Nat.mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul bu bv
      _ = _ := by rw [union,pow_add];ring

theorem roots_subpower (e : ℕ) :
    ∃ C : ℕ, ∀ q a : ℕ, 0<q → a.Coprime q → (roots q a).card^e ≤ C*q := by
  refine ⟨(4^e)^(4^e),?_⟩
  intro q a hq cop
  have s : small q (4^e) ⊆ range (4^e) := fun x hx => mem_range.mpr (mem_filter.mp hx).2
  have b : (small q (4^e)).card ≤ 4^e := by simpa using Finset.card_le_card s
  rw [Nat.mul_comm]
  apply ((local_product q e cop).resolve_right hq.ne').trans
  exact Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by positivity) b)

#print axioms RudinsConjecture.ResidueBounds.prime_power_four
#print axioms RudinsConjecture.ResidueBounds.roots_subpower
end RudinsConjecture.ResidueBounds
end

/-! The coefficient gap away from the optimum 2- and 3-parts of the difference. -/
noncomputable section
namespace RudinsConjecture.ResidueBounds

theorem away_six (q a : ℕ) (hq : 1<q) (hs : q.Coprime 6) (ha : a.Coprime q) :
    5*(roots q a).card^2 ≤ 4*q := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p k hp hk =>
    have cop : p.Coprime 6 := Nat.Coprime.of_dvd_left (dvd_pow_self _ hk.ne') hs
    have h5 : 5 ≤ p := by
      by_contra! lt
      have small : ∀ p : Fin 5, ¬ ((p:ℕ).Prime ∧ (p:ℕ).Coprime 6) := by decide
      exact small ⟨p,lt⟩ ⟨hp,cop⟩
    have root := odd_prime_power hp (by omega) k ha
    have pp := Nat.le_self_pow hk.ne' p
    nlinarith only [Nat.pow_le_pow_left root 2,h5,pp]
  | coprime u v hu hv hc ih jh =>
    have α := ih hu (Nat.coprime_mul_iff_left.mp hs).1 (Nat.coprime_mul_iff_right.mp ha).1
    have β := jh hv (Nat.coprime_mul_iff_left.mp hs).2 (Nat.coprime_mul_iff_right.mp ha).2
    have uv := Nat.pow_le_pow_left (roots_mul_le (by omega) (by omega) hc a) 2
    rw [mul_pow] at uv
    have un : (roots u a).card^2 ≤ u := by omega
    have both := Nat.mul_le_mul un β
    nlinarith only [both,uv]

theorem binary_coefficient (u a : ℕ) (ha : a.Coprime (2^u)) :
    (roots (2^u) a).card^2 ≤ 2*2^u ∧ (u≠3 → (roots (2^u) a).card^2 ≤ 2^u) := by
  by_cases small : u<3
  · have bd := Nat.pow_le_pow_left (dyadic_totient ha) 2
    have smallTot : ∀ j : Fin 3, (2^(j:ℕ)).totient^2 ≤ 2^(j:ℕ) := by decide
    have lim : (roots (2^u) a).card^2 ≤ (2:ℕ)^u := bd.trans (smallTot ⟨u,small⟩)
    exact ⟨lim.trans (by omega),fun _ => lim⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤u by omega)
    have bd := Nat.pow_le_pow_left (dyadic_large k ha) 2
    have low := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤k+3 by omega)
    refine ⟨by norm_num at bd low; omega,?_⟩
    intro h
    have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤k+3 by omega)
    norm_num at bd lo
    omega

theorem ternary_coefficient (v a : ℕ) (ha : a.Coprime (3^v)) :
    3*(roots (3^v) a).card^2 ≤ 4*3^v ∧ (v≠1 → (roots (3^v) a).card^2 ≤ 3^v) := by
  by_cases hz : v=0
  · subst v
    have bd : (roots 1 a).card ≤ 1 := by
      simpa [roots] using Finset.card_le_card (Finset.filter_subset (fun r => r^2 ≡ a [MOD 1]) (Finset.range 1))
    simp only [pow_zero,mul_one]
    have b2 : (roots 1 a).card^2 ≤ 1 := (Nat.pow_le_pow_left bd 2).trans (by decide)
    exact ⟨by omega,fun _ => b2⟩
  · have bd := Nat.pow_le_pow_left (odd_prime_power (by decide : Nat.Prime 3) (by decide) v ha) 2
    have lo := Nat.le_self_pow hz 3
    refine ⟨by norm_num at bd; omega,?_⟩
    intro h
    have l := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤v by omega)
    norm_num at bd l
    omega

#print axioms RudinsConjecture.ResidueBounds.away_six
#print axioms RudinsConjecture.ResidueBounds.binary_coefficient
#print axioms RudinsConjecture.ResidueBounds.ternary_coefficient
end RudinsConjecture.ResidueBounds
end

/-! A strict, uniform coefficient gap for every primitive difference other than 24. -/
noncomputable section
namespace RudinsConjecture.ResidueBounds

private theorem combine (u v r a : ℕ) (hr : 0<r) (h6 : r.Coprime 6)
    (ha : a.Coprime (2^u*(3^v*r))) (hne : 2^u*(3^v*r) ≠ 24) :
    15*(roots (2^u*(3^v*r)) a).card^2 ≤ 32*(2^u*(3^v*r)) := by
  let U := 2^u
  let V := 3^v
  let X := (roots U a).card^2
  let Y := (roots V a).card^2
  let Z := (roots r a).card^2
  have two : Nat.Coprime 2 r := (Nat.Coprime.of_dvd_right (by decide : 2∣6) h6).symm
  have three : Nat.Coprime 3 r := (Nat.Coprime.of_dvd_right (by decide : 3∣6) h6).symm
  have hj : U.Coprime (V*r) := Nat.coprime_mul_iff_right.mpr
    ⟨((by decide : Nat.Coprime 2 3).pow_right _).pow_left _,two.pow_left _⟩
  have hk : V.Coprime r := three.pow_left _
  have posV : 0<V := by dsimp [V];positivity
  have e := roots_mul_le (m:=U) (n:=V*r) (by dsimp [U];positivity) (by positivity) hj a
  have f := roots_mul_le posV hr hk a
  have count : (roots (U*(V*r)) a).card^2 ≤ X*Y*Z := by
    have b := Nat.pow_le_pow_left (e.trans (Nat.mul_le_mul_left _ f)) 2
    simpa only [X,Y,Z,mul_pow,mul_assoc] using b
  have ac := Nat.coprime_mul_iff_right.mp ha
  have ac' := Nat.coprime_mul_iff_right.mp ac.2
  have b := binary_coefficient u a ac.1
  have t := ternary_coefficient v a ac'.1
  change X ≤ 2*U ∧ (u≠3 → X ≤ U) at b
  change 3*Y ≤ 4*V ∧ (v≠1 → Y ≤ V) at t
  change 15*(roots (U*(V*r)) a).card^2 ≤ 32*(U*(V*r))
  apply (Nat.mul_le_mul_left 15 count).trans
  by_cases h : r=1
  · have unit : Z ≤ 1 := by
      dsimp [Z];rw [h]
      have tmp : (roots 1 a).card ≤ 1 := by
        simpa [roots] using Finset.card_le_card (Finset.filter_subset (fun x => x^2 ≡ a [MOD 1]) (Finset.range 1))
      exact (Nat.pow_le_pow_left tmp 2).trans (by decide)
    have less : X*Y*Z ≤ X*Y := by simpa using Nat.mul_le_mul_left (X*Y) unit
    have mag : u ≠ 3 ∨ v ≠ 1 := by
      by_contra! bad
      exact hne (by rw [bad.1,bad.2,h];decide)
    rw [h,mul_one]
    rcases mag with bu|tv
    · have w := Nat.mul_le_mul (b.2 bu) t.1
      nlinarith only [w,less,Nat.zero_le (U*V)]
    · have w := Nat.mul_le_mul b.1 (t.2 tv)
      nlinarith only [w,less,Nat.zero_le (U*V)]
  · have last : 5*Z ≤ 4*r := away_six r a (by omega) h6 ac'.2
    have w := Nat.mul_le_mul (Nat.mul_le_mul b.1 t.1) last
    nlinarith only [w]

theorem coefficient_gap (q a : ℕ) (hq : 0<q) (ha : a.Coprime q) (exc : q≠24) :
    15*(roots q a).card^2 ≤ 32*q := by
  let u := q.factorization 2
  let s := q / 2^u
  let v := s.factorization 3
  let r := s / 3^v
  have es : 2^u*s=q := Nat.ordProj_mul_ordCompl_eq_self q 2
  have hs : 0<s := Nat.ordCompl_pos 2 hq.ne'
  have er : 3^v*r=s := Nat.ordProj_mul_ordCompl_eq_self s 3
  have hr : 0<r := Nat.ordCompl_pos 3 hs.ne'
  have h2 : Nat.Coprime 2 s := Nat.coprime_ordCompl Nat.prime_two hq.ne'
  have h3 : Nat.Coprime 3 r := Nat.coprime_ordCompl (by decide : Nat.Prime 3) hs.ne'
  have h2r := Nat.Coprime.of_dvd_right (show r∣s from Nat.ordCompl_dvd s 3) h2
  have h6 : r.Coprime 6 := Nat.coprime_mul_iff_right.mpr ⟨h2r.symm,h3.symm⟩
  have e : 2^u*(3^v*r)=q := by rw [er,es]
  simpa only [e] using combine u v r a hr h6 (e ▸ ha) (e ▸ exc)

#print axioms RudinsConjecture.ResidueBounds.coefficient_gap
end RudinsConjecture.ResidueBounds
end
