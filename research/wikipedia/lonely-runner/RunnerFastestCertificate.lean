import RunnerAntipodeCoordinates

/-! Rational approximations obtained by moving a fastest runner exactly to its antipode. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

theorem odd_phase {a : ℤ} (ha : Odd a) : dist (((a:ℝ)/2:ℝ) : Circle) 0 = 1/2 := by
  obtain ⟨j,rfl⟩ := ha
  have hz : ((j:ℝ) : Circle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p:=1)).2 ⟨j,by simp⟩
  have he : ((2*j+1 : ℤ):ℝ)/2 = (j:ℝ) + 1/2 := by push_cast; ring
  rw [he,AddCircle.coe_add,hz,zero_add,dist_zero_right,AddCircle.norm_half_period_eq]
  norm_num

theorem exact_of_integer_ratios {k P : ℕ} (hk : 0<k) (hP : 0<P) (v : Fin k → ℕ)
    (a : ℤ) (b : Fin k → ℤ) (hb : ∀ i, Odd (b i))
    (he : ∀ i, a*(v i:ℤ)=b i*(P:ℤ)) : deltaTuple (fun i => (v i:ℤ)) = 1/2 := by
  refine le_antisymm (delta_le_half hk _) (candidate_le hk _ (((a:ℝ)/(2*P):ℝ) : Circle) _ ?_)
  intro i
  have e : (v i:ℝ)*((a:ℝ)/(2*P)) = b i/2 := by
    have hreal : (a:ℝ)*v i = b i*(P:ℝ) := by exact_mod_cast he i
    field_simp
    nlinarith
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
  push_cast
  rw [e,odd_phase (hb i)]

theorem integer_residual {P : ℕ} (v : ℕ) (hv : v ≤ P) (x ε : ℝ) (hε : 0 ≤ ε)
    (a b : ℤ) (ha : |2*(P:ℝ)*x-a| ≤ 2*ε) (hb : |2*(v:ℝ)*x-b| ≤ 2*ε) :
    |(a*v-b*P : ℤ)| ≤ (4*ε*P : ℝ) := by
  push_cast
  have id : (a:ℝ)*v-b*P =
      (P:ℝ)*(2*(v:ℝ)*x-b) - (v:ℝ)*(2*(P:ℝ)*x-a) := by ring
  rw [id]
  calc
    _ ≤ |(P:ℝ)*(2*(v:ℝ)*x-b)|+|(v:ℝ)*(2*(P:ℝ)*x-a)| := abs_sub _ _
    _ ≤ (P:ℝ)*(2*ε)+(v:ℝ)*(2*ε) := by
      simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg P : (0:ℝ) ≤ _),
        abs_of_nonneg (Nat.cast_nonneg v : (0:ℝ) ≤ _)]
      gcongr
    _ ≤ 4*ε*P := by
      have : (v:ℝ) ≤ P := by exact_mod_cast hv
      nlinarith [mul_nonneg (sub_nonneg.mpr this) hε]

theorem fastest_grid {k : ℕ} (v : Fin k → ℕ) (j : Fin k)
    (hmax : ∀ i, v i ≤ v j) {H : ℕ} (hH : 3 ≤ H)
    (hclose : 1/2-1/(H:ℝ) < deltaTuple (fun i => (v i:ℤ)))
    : ∃ a : ℤ, 0 ≤ a ∧ a ≤ 2*(v j:ℤ) ∧ Odd a ∧ ∃ b : Fin k → ℤ,
      (∀ i, Odd (b i)) ∧ (∀ i, (H:ℤ)*|a*v i-b i*v j| ≤ 4*v j) := by
  obtain ⟨t,ht⟩ := near_time _ hclose
  let x := AddCircle.equivIco (1:ℝ) 0 t
  have hx0 : 0 ≤ (x:ℝ) := x.2.1
  have hx1 : (x:ℝ) < 1 := by simpa using x.2.2
  have hw (i : Fin k) : ∃ b : ℤ, Odd b ∧ |2*((v i:ℝ)*x)-b| ≤ 2*(1/(H:ℝ)) := by
    apply odd_approximation
    have he : (((v i:ℝ)*x:ℝ) : Circle) = (v i:ℤ) • t := by
      rw [show (v i:ℝ)*(x:ℝ)=(v i:ℤ) • (x:ℝ) by simp,AddCircle.coe_zsmul]
      simp [x]
    rw [he]
    exact (ht i).le
  choose b hob hab using hw
  have hhr : (3:ℝ) ≤ H := by exact_mod_cast hH
  have heps : 2*(1/(H:ℝ)) < 1 := by
    rw [mul_one_div,div_lt_one (by positivity)]
    linarith
  have Hpos : 0<(H:ℝ) := by positivity
  have hr := abs_le.mp (hab j)
  have ha0 : -1<(b j:ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg (v j) : (0:ℝ)≤_) hx0]
  have ha1 : (b j:ℝ)<2*(v j:ℝ)+1 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (v j) : (0:ℝ)≤_) (sub_nonneg.mpr hx1.le)]
  have al : (-1:ℤ)<b j := by exact_mod_cast ha0
  have au : b j<2*(v j:ℤ)+1 := by exact_mod_cast ha1
  refine ⟨b j,by omega,by omega,hob j,b,hob,fun i => ?_⟩
  · have hi := integer_residual (v i) (hmax i) x (1/(H:ℝ)) (by positivity) (b j) (b i)
      (by simpa [mul_assoc] using hab j) (by simpa [mul_assoc] using hab i)
    have hmul := mul_le_mul_of_nonneg_left hi Hpos.le
    have he : (H:ℝ)*(4*(1/(H:ℝ))*(v j:ℝ))=4*(v j:ℝ) := by field_simp
    rw [he] at hmul
    exact_mod_cast hmul


theorem rational_certificate {k : ℕ} (hk : 0<k) (v : Fin k → ℕ) (j : Fin k)
    (hmax : ∀ i, v i ≤ v j) (hp : 0<v j) {H : ℕ} (hH : 3 ≤ H)
    (hclose : 1/2-1/(H:ℝ) < deltaTuple (fun i => (v i:ℤ)))
    (hmiss : deltaTuple (fun i => (v i:ℤ)) < 1/2) :
    ∃ a : ℤ, 0 ≤ a ∧ a ≤ 2*(v j:ℤ) ∧ Odd a ∧ ∃ b : Fin k → ℤ,
      (∀ i, Odd (b i)) ∧ (∀ i, (H:ℤ)*|a*v i-b i*v j| ≤ 4*v j) ∧
      ∃ i, a*v i ≠ b i*v j := by
  obtain ⟨a,al,au,ha,b,hb,hc⟩ := fastest_grid v j hmax hH hclose
  refine ⟨a,al,au,ha,b,hb,hc,?_⟩
  by_contra! h
  exact hmiss.ne (exact_of_integer_ratios hk hp v a b hb h)

#print axioms LonelyRunnerConjecture.HalfScale.fastest_grid
#print axioms LonelyRunnerConjecture.HalfScale.exact_of_integer_ratios
#print axioms LonelyRunnerConjecture.HalfScale.integer_residual
#print axioms LonelyRunnerConjecture.HalfScale.rational_certificate

end LonelyRunnerConjecture.HalfScale
