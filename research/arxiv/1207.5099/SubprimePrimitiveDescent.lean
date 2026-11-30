import FormalConjectures.Arxiv.«1207.5099».SubprimeFibonacci

/-! Exact compatibility of a dilation with one step of the subprime Fibonacci recurrence. -/
namespace Arxiv.«1207.5099».DilationBasins

def divideStep (s : ℕ × ℕ) : ℕ × ℕ :=
  (s.2,(s.1+s.2)/(s.1+s.2).minFac)

def dilate (g : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (g*s.1,g*s.2)

theorem least_factor_product {g n : ℕ} (hg : 1<g) (hn : 1<n) :
    (g*n).minFac=min g.minFac n.minFac := by
  have pg := Nat.minFac_prime (by omega : g≠1)
  have pn := Nat.minFac_prime (by omega : n≠1)
  have hgn : 1<g*n := by nlinarith
  have pr := Nat.minFac_prime (by omega : g*n≠1)
  apply le_antisymm
  · apply le_min
    · exact Nat.minFac_le_of_dvd pg.two_le (dvd_mul_of_dvd_left (Nat.minFac_dvd _) _)
    · exact Nat.minFac_le_of_dvd pn.two_le (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _)
  · rcases pr.dvd_mul.mp (Nat.minFac_dvd (g*n)) with h|h
    · exact (min_le_left ..).trans (Nat.minFac_le_of_dvd pr.two_le h)
    · exact (min_le_right ..).trans (Nat.minFac_le_of_dvd pr.two_le h)

theorem dilate_good {g x y : ℕ} (hg : 1<g) (hx : 0<x) (hy : 0<y)
    (ok : (x+y).minFac ≤ g.minFac) :
    step (dilate g (x,y))=dilate g (divideStep (x,y)) := by
  have s : 1<x+y := by omega
  have gs : 1<g*(x+y) := by nlinarith
  have comp := Nat.not_prime_mul (by omega : g≠1) (by omega : x+y≠1)
  simp only [step,dilate,divideStep,←Nat.mul_add,subprimePart,
    if_neg (by omega : ¬g*(x+y)<2),if_neg comp,least_factor_product hg s,min_eq_right ok]
  rw [Nat.mul_div_assoc _ (Nat.minFac_dvd _)]

theorem dilate_bad {g x y : ℕ} (hg : 1<g) (hx : 0<x) (hy : 0<y)
    (bad : g.minFac < (x+y).minFac) : ¬g ∣ (step (dilate g (x,y))).2 := by
  have s : 1<x+y := by omega
  have gs : 1<g*(x+y) := by nlinarith
  have comp := Nat.not_prime_mul (by omega : g≠1) (by omega : x+y≠1)
  simp only [step,dilate,←Nat.mul_add,subprimePart,
    if_neg (by omega : ¬g*(x+y)<2),if_neg comp,least_factor_product hg s,min_eq_left bad.le]
  rintro ⟨c,hc⟩
  have q := Nat.div_mul_cancel (dvd_mul_of_dvd_left (Nat.minFac_dvd g) (x+y))
  rw [hc,Nat.mul_assoc] at q
  have q' := Nat.eq_of_mul_eq_mul_left (show 0<g by omega) q
  have d : g.minFac ∣ x+y := ⟨c,by rw [←q',Nat.mul_comm]⟩
  exact bad.not_ge (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : g≠1)).two_le d)



theorem subprime_dvd (n : ℕ) : subprimePart n ∣ n := by
  unfold subprimePart
  split <;> try exact dvd_refl _
  split
  · exact dvd_refl _
  · exact Nat.div_dvd_of_dvd (Nat.minFac_dvd _)

theorem common_before {g : ℕ} (s : ℕ × ℕ) (h₁ : g ∣ (step s).1) (h₂ : g ∣ (step s).2) :
    g ∣ s.1 ∧ g ∣ s.2 := by
  have hb : g∣s.2 := h₁
  have both := h₂.trans (subprime_dvd (s.1+s.2))
  exact ⟨(Nat.dvd_add_iff_left hb).mpr both,hb⟩

/-- A common divisor at a later state divides both initial coordinates. -/
theorem common_before_iterate {g : ℕ} (s : ℕ × ℕ) (k : ℕ)
    (h₁ : g ∣ ((step^[k]) s).1) (h₂ : g ∣ ((step^[k]) s).2) : g∣s.1 ∧ g∣s.2 := by
  induction k generalizing s with
  | zero => exact ⟨h₁,h₂⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h₁ h₂
    have h := ih (step s) h₁ h₂
    exact common_before s h.1 h.2

theorem divide_positive {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2) :
    0<(divideStep s).1 ∧ 0<(divideStep s).2 := by
  have two : 1<s.1+s.2 := by omega
  have pr := Nat.minFac_prime (by omega : s.1+s.2≠1)
  exact ⟨hb,Nat.div_pos (Nat.minFac_le (by omega)) pr.pos⟩

theorem divide_coprime {s : ℕ × ℕ} (h : Nat.Coprime s.1 s.2) :
    Nat.Coprime (divideStep s).1 (divideStep s).2 := by
  have old : Nat.Coprime s.2 (s.1+s.2) := by
    rw [Nat.Coprime, Nat.gcd_add_self_right];exact h.symm
  exact old.of_dvd_right (Nat.div_dvd_of_dvd (Nat.minFac_dvd _))

theorem half_bound (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    (divideStep (a,b)).2 ≤ (a+b)/2 := by
  have p := Nat.minFac_prime (by omega : a+b≠1)
  exact Nat.div_le_div_left p.two_le (by decide)

theorem two_step_descent {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2) (ne : s.1≠s.2) :
    max (divideStep (divideStep s)).1 (divideStep (divideStep s)).2 < max s.1 s.2 := by
  rcases s with ⟨a,b⟩
  change a≠b at ne
  change 0<a at ha
  change 0<b at hb
  have c := half_bound a b ha hb
  have pos := divide_positive (s:=(a,b)) ha hb
  let v := (divideStep (a,b)).2
  have h : v < max a b := by dsimp only [v];omega
  have d := half_bound b v hb pos.2
  change max v (divideStep (b,v)).2 < max a b
  omega

#print axioms Arxiv.«1207.5099».DilationBasins.least_factor_product
#print axioms Arxiv.«1207.5099».DilationBasins.dilate_good
#print axioms Arxiv.«1207.5099».DilationBasins.dilate_bad
#print axioms Arxiv.«1207.5099».DilationBasins.subprime_dvd
#print axioms Arxiv.«1207.5099».DilationBasins.common_before
#print axioms Arxiv.«1207.5099».DilationBasins.common_before_iterate
#print axioms Arxiv.«1207.5099».DilationBasins.divide_positive
#print axioms Arxiv.«1207.5099».DilationBasins.divide_coprime
#print axioms Arxiv.«1207.5099».DilationBasins.half_bound
#print axioms Arxiv.«1207.5099».DilationBasins.two_step_descent
end Arxiv.«1207.5099».DilationBasins
