import SquareRootNormStep

/-! Integer expressions in a tower of real square roots, with a common upper bound for
all choices of signs. The generators may coincide and may include squares or zero. -/
namespace PolyTime.RadicalSeparation

def Bounded : List ℕ → ℝ → ℝ → Prop
  | [], x, H => (∃ z : ℤ, x = z) ∧ |x| ≤ H
  | d :: ds, x, H =>
    ∃ a b A B : ℝ, Bounded ds a A ∧ Bounded ds b B ∧
      x = a + Real.sqrt d * b ∧ A + Real.sqrt d * B ≤ H

theorem Bounded.abs_le {ds : List ℕ} {x H : ℝ} (h : Bounded ds x H) : |x| ≤ H := by
  induction ds generalizing x H with
  | nil => exact h.2
  | cons d ds ih =>
    obtain ⟨a,b,A,B,ha,hb,rfl,hsize⟩ := h
    calc
      |a + Real.sqrt d * b| ≤ |a| + |Real.sqrt d * b| := abs_add_le ..
      _ = |a| + Real.sqrt d * |b| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ A + Real.sqrt d * B := by gcongr <;> apply ih <;> assumption
      _ ≤ H := hsize

theorem Bounded.mono {ds : List ℕ} {x H K : ℝ} (h : Bounded ds x H) (hHK : H ≤ K) :
    Bounded ds x K := by
  cases ds with
  | nil => exact ⟨h.1, h.2.trans hHK⟩
  | cons d ds =>
    obtain ⟨a,b,A,B,ha,hb,hx,hsize⟩ := h
    exact ⟨a,b,A,B,ha,hb,hx,hsize.trans hHK⟩

theorem bounded_integer (ds : List ℕ) (z : ℤ) : Bounded ds (z:ℝ) |(z:ℝ)| := by
  induction ds generalizing z with
  | nil => exact ⟨⟨z,rfl⟩,le_rfl⟩
  | cons d ds ih =>
    refine ⟨z,0,|(z:ℝ)|,0,ih z,?_,by simp,by simp⟩
    simpa using ih 0

theorem Bounded.neg {ds : List ℕ} {x H : ℝ} (h : Bounded ds x H) : Bounded ds (-x) H := by
  induction ds generalizing x H with
  | nil =>
    obtain ⟨⟨z,rfl⟩,hz⟩ := h
    exact ⟨⟨-z, by simp⟩,by simpa using hz⟩
  | cons d ds ih =>
    obtain ⟨a,b,A,B,ha,hb,rfl,hsize⟩ := h
    exact ⟨-a,-b,A,B,ih ha,ih hb,by ring,hsize⟩

theorem Bounded.add {ds : List ℕ} {x y H K : ℝ} (h : Bounded ds x H) (k : Bounded ds y K) :
    Bounded ds (x+y) (H+K) := by
  induction ds generalizing x y H K with
  | nil =>
    obtain ⟨⟨a,rfl⟩,ha⟩ := h
    obtain ⟨⟨b,rfl⟩,hb⟩ := k
    exact ⟨⟨a+b,by simp⟩,(abs_add_le ..).trans (add_le_add ha hb)⟩
  | cons d ds ih =>
    obtain ⟨a,b,A,B,ha,hb,rfl,hs⟩ := h
    obtain ⟨c,e,C,E,hc,he,rfl,ht⟩ := k
    exact ⟨a+c,b+e,A+C,B+E,ih ha hc,ih hb he,by ring,by linarith [mul_add (Real.sqrt d) B E]⟩

theorem Bounded.scale {ds : List ℕ} {x H : ℝ} (h : Bounded ds x H) (n : ℕ) :
    Bounded ds ((n:ℝ)*x) ((n:ℝ)*H) := by
  induction ds generalizing x H with
  | nil =>
    obtain ⟨⟨z,rfl⟩,hz⟩ := h
    refine ⟨⟨(n:ℤ)*z,by push_cast; rfl⟩,?_⟩
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
  | cons d ds ih =>
    obtain ⟨a,b,A,B,ha,hb,rfl,hs⟩ := h
    refine ⟨n*a,n*b,n*A,n*B,ih ha,ih hb,by ring,?_⟩
    calc
      _ = (n:ℝ)*(A+Real.sqrt d*B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

theorem Bounded.mul {ds : List ℕ} {x y H K : ℝ} (h : Bounded ds x H) (k : Bounded ds y K) :
    Bounded ds (x*y) (H*K) := by
  induction ds generalizing x y H K with
  | nil =>
    obtain ⟨⟨a,rfl⟩,ha⟩ := h
    obtain ⟨⟨b,rfl⟩,hb⟩ := k
    refine ⟨⟨a*b,by simp⟩,?_⟩
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  | cons d ds ih =>
    obtain ⟨a,b,A,B,ha,hb,rfl,hs⟩ := h
    obtain ⟨c,e,C,E,hc,he,rfl,ht⟩ := k
    have sq := Real.sq_sqrt (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
    have H0 : 0 ≤ A + Real.sqrt d * B :=
      add_nonneg ((abs_nonneg _).trans ha.abs_le)
        (mul_nonneg (Real.sqrt_nonneg _) ((abs_nonneg _).trans hb.abs_le))
    have K0 : 0 ≤ C + Real.sqrt d * E :=
      add_nonneg ((abs_nonneg _).trans hc.abs_le)
        (mul_nonneg (Real.sqrt_nonneg _) ((abs_nonneg _).trans he.abs_le))
    refine ⟨a*c+d*(b*e),a*e+b*c,A*C+d*(B*E),A*E+B*C,
      (ih ha hc).add ((ih hb he).scale d),(ih ha he).add (ih hb hc),?_,?_⟩
    · linear_combination b*e*sq
    · calc
        _ = (A+Real.sqrt d*B)*(C+Real.sqrt d*E) := by linear_combination -B*E*sq
        _ ≤ _ := mul_le_mul hs ht K0 (H0.trans hs)

#print axioms PolyTime.RadicalSeparation.Bounded.abs_le
#print axioms PolyTime.RadicalSeparation.Bounded.mono
#print axioms PolyTime.RadicalSeparation.bounded_integer
#print axioms PolyTime.RadicalSeparation.Bounded.neg
#print axioms PolyTime.RadicalSeparation.Bounded.add
#print axioms PolyTime.RadicalSeparation.Bounded.scale
#print axioms PolyTime.RadicalSeparation.Bounded.mul
end PolyTime.RadicalSeparation
