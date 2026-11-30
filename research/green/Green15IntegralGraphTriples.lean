import FormalConjectures.GreensOpenProblems.«15»

/-! Converting an integer midpoint obstruction into the literal graph condition. -/

namespace Green15IntegralGraphTriples

open scoped NNReal

def noMidpoint (f : ℕ → ℤ) : Prop :=
  ∀ i j k : ℕ, i + k = j + j → f i + f k = f j + f j → i = j

theorem graph_free {f : ℕ → ℤ} (hf : noMidpoint f) :
    Set.IsAPOfLengthFree {((n, f n) : ℤ × ℤ) | (n : ℕ)} 3 := by
  intro t ht hap
  obtain ⟨a, d, hcard, hset⟩ := hap
  have mem (m : ℕ) (hm : (m : ℕ∞) < 3) :
      a + m • d ∈ {((n, f n) : ℤ × ℤ) | (n : ℕ)} :=
    ht (hset ▸ ⟨m, hm, rfl⟩)
  obtain ⟨i, hi⟩ := mem 0 (by decide)
  obtain ⟨j, hj⟩ := mem 1 (by decide)
  obtain ⟨k, hk⟩ := mem 2 (by decide)
  have u : ((i : ℤ), f i) = a := by simpa using hi
  have v : ((j : ℤ), f j) = a + d := by simpa using hj
  have w : ((k : ℤ), f k) = a + (d + d) := by simpa only [two_nsmul] using hk
  have ij := hf i j k (by
    have h₁ := congrArg Prod.fst u
    have h₂ := congrArg Prod.fst v
    have h₃ := congrArg Prod.fst w
    simp only [Prod.fst_add] at *; omega) (by
    have h₁ := congrArg Prod.snd u
    have h₂ := congrArg Prod.snd v
    have h₃ := congrArg Prod.snd w
    simp only [Prod.snd_add] at *; omega)
  subst j
  have hd : d = 0 := by have := u.symm.trans v; simpa using this.symm
  subst d
  have sing : t = {a} := by
    rw [hset]
    ext x
    simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by decide, h.symm⟩⟩
  rw [sing] at hcard
  simpa using hcard.symm.le

theorem shear {f : ℕ → ℤ} (hf : noMidpoint f) (c : ℤ) :
    noMidpoint (fun n => f n + c * n) := by
  intro i j k h h'
  apply hf i j k h
  have eq : (i : ℤ) + k = j + j := by exact_mod_cast h
  linarith [congrArg (c * ·) eq]

theorem lipschitz_of_steps {f : ℕ → ℤ} {K : ℝ≥0}
    (h : ∀ n, dist (f n) (f (n + 1)) ≤ (K : ℝ)) : LipschitzWith K f := by
  have add (a d : ℕ) : dist (f a) (f (a + d)) ≤ K * (d : ℝ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc dist (f a) (f (a + (d + 1))) ≤ dist (f a) (f (a + d)) + dist (f (a + d)) (f (a + d + 1)) :=
            dist_triangle _ _ _
        _ ≤ K * (d : ℝ) + K := add_le_add ih (h _)
        _ = K * ((d + 1 : ℕ) : ℝ) := by push_cast; ring
  have forward (a b : ℕ) (h : a ≤ b) : dist (f a) (f b) ≤ (K : ℝ) * dist a b := by
    have hd : dist a b = ((b - a : ℕ) : ℝ) := by
      rw [Nat.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h)), Nat.cast_sub h]
    simpa [Nat.add_sub_of_le h, hd] using add a (b - a)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  exact (le_total a b).elim (forward a b) (fun h => by simpa [dist_comm] using forward b a h)

end Green15IntegralGraphTriples

#print axioms Green15IntegralGraphTriples.noMidpoint
#print axioms Green15IntegralGraphTriples.graph_free
#print axioms Green15IntegralGraphTriples.shear
#print axioms Green15IntegralGraphTriples.lipschitz_of_steps
