import SquareRootBoundedTower

/-! Uniform separation in terms of the number of specified generators. -/
namespace PolyTime.RadicalSeparation

theorem Bounded.separation {ds : List ℕ} {x H : ℝ} (h : Bounded ds x H)
    (hH : 1 ≤ H) (hx : x ≠ 0) : H ≤ |x| * H^(2^ds.length) := by
  induction ds generalizing x H with
  | nil =>
    obtain ⟨⟨z,rfl⟩,_⟩ := h
    have nz : z ≠ 0 := by exact_mod_cast hx
    have hz : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs nz
    simpa using mul_le_mul_of_nonneg_right hz (zero_le_one.trans hH)
  | cons d ds ih =>
    obtain ⟨a,b,A,B,ha,hb,rfl,hs⟩ := h
    let u := Real.sqrt (d:ℝ)
    have u0 : 0 ≤ u := Real.sqrt_nonneg _
    have sq : u^2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
    have A0 := (abs_nonneg _).trans ha.abs_le
    have B0 := (abs_nonneg _).trans hb.abs_le
    have C0 := mul_nonneg u0 B0
    have hAB : A + u*B ≤ H := hs
    have ah : A ≤ H := by linarith
    have mass : |a| + |u*b| ≤ H := by
      rw [abs_mul,abs_of_nonneg u0]
      exact (add_le_add ha.abs_le (mul_le_mul_of_nonneg_left hb.abs_le u0)).trans hAB
    have nrm : Bounded ds (a^2-(u*b)^2) (H^2) := by
      have h := (ha.mul ha).add (((hb.mul hb).scale d).neg)
      have val : a*a + -((d:ℝ)*(b*b)) = a^2-(u*b)^2 := by linear_combination b^2*sq
      rw [val] at h
      apply h.mono
      calc
        A*A + d*(B*B) ≤ (A+u*B)^2 := by
          nlinarith [mul_nonneg A0 C0,congrArg (fun v : ℝ => v*B^2) sq]
        _ ≤ H^2 := by nlinarith [mul_self_le_mul_self (add_nonneg A0 C0) hAB]
    have twoH : 1 ≤ H^2 := by nlinarith
    have bound := quadratic_step hH mass (fun z => ih (ha.mono ah) hH z)
      (fun z => ih nrm twoH z) hx
    simpa [List.length_cons,pow_succ, Nat.mul_comm,u] using bound

theorem Bounded.lift {ds : List ℕ} {v H : ℝ} (h : Bounded ds v H) (d : ℕ) :
    Bounded (d::ds) v H := by
  exact ⟨v,0,H,0,h,by simpa using bounded_integer ds 0,by simp,by simp⟩

theorem bounded_generator {d : ℕ} {ds : List ℕ} (hd : d ∈ ds) :
    Bounded ds (Real.sqrt d) (Real.sqrt d) := by
  induction ds with
  | nil => simp at hd
  | cons e ds ih =>
    rcases List.mem_cons.mp hd with rfl | later
    · exact ⟨0,1,0,1,by simpa using bounded_integer ds 0,by simpa using bounded_integer ds 1,
        by simp,by simp⟩
    · exact (ih later).lift e

def Covered (ds : List ℕ) (n : ℕ) : Prop :=
  ∃ (c : ℕ) (factors : List ℕ), (∀ d ∈ factors, d ∈ ds) ∧ n = c^2 * factors.prod

theorem bounded_root_product (ds factors : List ℕ) (hf : ∀ d ∈ factors, d ∈ ds) :
    Bounded ds (Real.sqrt factors.prod) (Real.sqrt factors.prod) := by
  induction factors with
  | nil => simpa using bounded_integer ds 1
  | cons d l ih =>
    have a := bounded_generator (hf d (by simp))
    have b := ih (fun x hx => hf x (by simp [hx]))
    simpa [Real.sqrt_mul (Nat.cast_nonneg d)] using a.mul b

theorem Covered.bounded {ds : List ℕ} {n : ℕ} (h : Covered ds n) :
    Bounded ds (Real.sqrt n) (Real.sqrt n) := by
  obtain ⟨c,factors,hf,rfl⟩ := h
  have h := (bounded_root_product ds factors hf).scale c
  simpa [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul, Real.sqrt_sq (Nat.cast_nonneg c)] using h

noncomputable def rootSum (l : List ℕ) := (l.map fun n => Real.sqrt (n:ℝ)).sum

theorem covered_sum {ds l : List ℕ} (h : ∀ n ∈ l, Covered ds n) :
    Bounded ds (rootSum l) (rootSum l) := by
  induction l with
  | nil => simpa [rootSum] using bounded_integer ds 0
  | cons a l ih =>
    exact (h a (by simp)).bounded.add (ih (fun n hn => h n (by simp [hn])))

theorem covered_gap {ds a b : List ℕ} (cov : ∀ n ∈ a ++ b, Covered ds n)
    {H : ℝ} (hH : 1 ≤ H) (hm : rootSum a + rootSum b ≤ H)
    (ne : rootSum a ≠ rootSum b) :
    H ≤ |rootSum a - rootSum b| * H ^ (2 ^ ds.length) := by
  have x := covered_sum (fun n hn => cov n (List.mem_append_left b hn))
  have y := covered_sum (fun n hn => cov n (List.mem_append_right a hn))
  exact (x.add y.neg).mono hm |>.separation hH (sub_ne_zero.mpr ne)

#print axioms PolyTime.RadicalSeparation.Bounded.separation
#print axioms PolyTime.RadicalSeparation.Bounded.lift
#print axioms PolyTime.RadicalSeparation.bounded_generator
#print axioms PolyTime.RadicalSeparation.bounded_root_product
#print axioms PolyTime.RadicalSeparation.Covered.bounded
#print axioms PolyTime.RadicalSeparation.covered_sum
#print axioms PolyTime.RadicalSeparation.covered_gap
end PolyTime.RadicalSeparation
