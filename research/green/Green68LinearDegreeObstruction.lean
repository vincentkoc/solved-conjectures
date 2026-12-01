import Green68SeparatedDegreeProfile
import Green68ParabolaProductWitness

/-! Every uniform degree witness for k=s+1 in Green 68 must be at least 2s. -/
namespace Green68LinearDegreeObstruction
open Green68SeparatedSecantGraphs Green68MonicGraphFactors Green68SeparatedDegreeProfile
open Green68ParabolaProductWitness

theorem finite_profile {p M s : ℕ} [Fact p.Prime] (pos : 0 < M) (mp : M < p)
    (budget : 2*M*s < p) (d : ℕ) :
    Green68.MeetsLinesInAtMost (s+1) (graph p M s) ∧
    (∀ F : Plane (ZMod p), F ≠ 0 → F.totalDegree ≤ d →
      (s-d/2)*(M-2*d) ≤ Green68.numOffCurve F (graph p M s)) ∧
    ∃ F : Plane (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ d ∧
      Green68.numOffCurve F (graph p M s) ≤ (s-d/2)*M := by
  refine ⟨line_bound mp budget,?_,?_⟩
  · intro F nz hd
    exact (Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.div_le_div_right hd) _)
      (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hd) _)).trans (lower_bound pos mp budget F nz)
  · let r := min s (d/2)
    refine ⟨witness p M r,witness_nonzero _ _ _,?_,?_⟩
    · rw [witness_degree]
      have := min_le_right s (d/2)
      dsimp [r];omega
    · have h := upper_bound (p:=p) (M:=M) (min_le_left s (d/2))
      have eqn : s-min s (d/2)=s-d/2 := by omega
      simpa only [r,eqn] using h

theorem large_prime_example {p s d : ℕ} [Fact p.Prime] (hs : 0 < s)
    (hd : d < 2*s) (large : 8*s*(d+1) < p) :
    ∃ A : Finset (Fin 2 → ZMod p), Green68.MeetsLinesInAtMost (s+1) A ∧
      ∀ F : Plane (ZMod p), F ≠ 0 → F.totalDegree ≤ d →
        (1/(4*(s:ℝ)))*p < (Green68.numOffCurve F A : ℝ) := by
  let M := (p-1)/(2*s)
  have hpos : 0 < 2*s := by omega
  have ppos := (Fact.out : p.Prime).pos
  have hi : p-1 < (2*s)*(M+1) := Nat.lt_mul_div_succ _ hpos
  have lo : M*(2*s) ≤ p-1 := Nat.div_mul_le_self _ _
  have pred : p-1+1=p := by omega
  have mp : M < p := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have budget : 2*M*s < p := by nlinarith
  have dM : 2*d < M := by
    by_contra! bad
    have h := Nat.mul_le_mul_left (2*s) (Nat.succ_le_succ bad)
    nlinarith
  have pos : 0 < M := by omega
  have Msplit : M-2*d+2*d=M := Nat.sub_add_cancel dM.le
  have scaled : p < 4*s*(M-2*d) := by
    have eqn := congrArg (fun t : ℕ => (2*s)*t) Msplit
    nlinarith
  obtain ⟨lines,low,_⟩ := finite_profile pos mp budget d
  refine ⟨graph p M s,lines,?_⟩
  intro F nz deg
  have h := low F nz deg
  have one : 1 ≤ s-d/2 := by omega
  have off : M-2*d ≤ Green68.numOffCurve F (graph p M s) :=
    (by simpa using Nat.mul_le_mul_right (M-2*d) one : M-2*d ≤ (s-d/2)*(M-2*d)).trans h
  have B : p < 4*s*Green68.numOffCurve F (graph p M s) :=
    scaled.trans_le (Nat.mul_le_mul_left _ off)
  have Br : (p:ℝ)<4*(s:ℝ)*(Green68.numOffCurve F (graph p M s):ℝ) := by exact_mod_cast B
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity)]
  linarith

theorem necessary_degree {s d : ℕ} (hs : 0 < s)
    (uniform : ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), Green68.MeetsLinesInAtMost (s+1) A →
        ∃ F : Plane (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ d ∧
          (Green68.numOffCurve F A : ℝ) ≤ ε*p) : 2*s ≤ d := by
  by_contra! hd
  obtain ⟨p₀,h⟩ := uniform (1/(4*(s:ℝ))) (by positivity)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max p₀ (8*s*(d+1)+1))
  let : Fact p.Prime := ⟨prime⟩
  have large := (le_max_right p₀ (8*s*(d+1)+1)).trans hp
  obtain ⟨A,lines,ob⟩ := large_prime_example (p:=p) hs hd (by omega)
  obtain ⟨F,nz,deg,good⟩ := h p ((le_max_left _ _).trans hp) A lines
  exact (ob F nz deg).not_ge good

#print axioms Green68LinearDegreeObstruction.finite_profile
#print axioms Green68LinearDegreeObstruction.large_prime_example
#print axioms Green68LinearDegreeObstruction.necessary_degree
end Green68LinearDegreeObstruction
