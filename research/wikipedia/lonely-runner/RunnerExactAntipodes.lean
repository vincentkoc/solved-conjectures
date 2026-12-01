import RunnerFastestCertificate

/-! Exact antipodes and the common two-adic order of all positive speeds. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

theorem odd_ne_zero {n : ℕ} (h : Odd n) : n≠0 := by
  obtain ⟨k,hk⟩ := h
  omega

theorem odd_order {n : ℕ} (h : Odd n) : n.factorization 2=0 :=
  Nat.factorization_eq_zero_of_not_dvd (by
    rintro ⟨t,ht⟩
    obtain ⟨k,hk⟩ := h
    omega)

theorem dyadic_order {e m : ℕ} (hm : Odd m) : (2^e*m).factorization 2=e := by
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (odd_ne_zero hm),Finsupp.add_apply,
    odd_order hm,Nat.factorization_pow_self Nat.prime_two,add_zero]

theorem common_order {a b : ℤ} {u v : ℕ} (ha : Odd a) (hb : Odd b)
    (hu : 0<u) (hv : 0<v) (h : a*u=b*v) : u.factorization 2=v.factorization 2 := by
  have he := congrArg Int.natAbs h
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  have hf := congrArg (fun k : ℕ => k.factorization 2) he
  simpa only [Nat.factorization_mul (odd_ne_zero ha.natAbs) hu.ne',
    Nat.factorization_mul (odd_ne_zero hb.natAbs) hv.ne',Finsupp.add_apply,odd_order ha.natAbs,
    odd_order hb.natAbs,zero_add] using hf

theorem equality_iff_orders {k : ℕ} (hk : 0<k) (v : Fin k → ℕ) (hv : ∀ i,0<v i) :
    deltaTuple (fun i => (v i:ℤ))=1/2 ↔ ∃ e : ℕ, ∀ i, (v i).factorization 2=e := by
  classical
  constructor
  · intro hit
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ v (Finset.univ_nonempty_iff.mpr
      ⟨⟨0,hk⟩⟩)
    let H := 4*v j+3
    have hH : 3≤H := by dsimp [H]; omega
    have hclose : 1/2-1/(H:ℝ)<deltaTuple (fun i => (v i:ℤ)) := by rw [hit]; simp; positivity
    obtain ⟨a,_,_,ha,b,hb,hc⟩ := fastest_grid v j (fun i => hj i (Finset.mem_univ _)) hH hclose
    refine ⟨(v j).factorization 2,fun i => common_order ha (hb i) (hv i) (hv j) ?_⟩
    by_contra hn
    have h₁ := Int.one_le_abs (sub_ne_zero.mpr hn)
    have hr := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg H : (0:ℤ) ≤ _)
    have hi := hc i
    have eh : (H:ℤ)=4*(v j:ℤ)+3 := by simp [H]
    rw [mul_one,eh] at hr
    rw [eh] at hi
    omega
  · rintro ⟨e,he⟩
    have dec (i : Fin k) : ∃ m, Odd m ∧ v i=2^e*m := by
      obtain ⟨r,m,hm,h⟩ := Nat.exists_eq_two_pow_mul_odd (hv i).ne'
      have hr : r=e := by rw [← he i,h,dyadic_order hm]
      exact ⟨m,hm,hr ▸ h⟩
    choose m hm hvv using dec
    refine exact_of_integer_ratios hk (P:=2^e) (by positivity) v 1 (fun i => (m i:ℤ)) ?_ ?_
    · intro i
      exact_mod_cast hm i
    · intro i
      rw [hvv]
      push_cast
      ring

#print axioms LonelyRunnerConjecture.HalfScale.equality_iff_orders

end LonelyRunnerConjecture.HalfScale
