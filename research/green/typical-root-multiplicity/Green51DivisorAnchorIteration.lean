import Green51FiniteDivisorCovers

/-! # Iteration of finite divisor covers for multiplicative constructions -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

open Finset Green33PeriodicDeficit
open scoped Classical

theorem anchors_eventual {P : ℕ→Prop} {L : ℕ} (h : ∀ p, L<p → P p) : Anchors P := by
  intro δ pos
  obtain ⟨S,ok,small⟩ := large_prime_cover L pos
  exact ⟨S,fun p hp => h p (ok p hp).2,small⟩

theorem uniform_bound {A : Finset ℕ} {P : ℕ→ℕ→Prop}
    (h : ∀ a∈A, ∃ L, ∀ n>L, P a n) : ∃ L, ∀ a∈A, ∀ n>L, P a n := by
  classical
  let bound := fun a => if ha : a∈A then (h a ha).choose else 0
  refine ⟨A.sup bound,fun a ha n hn => (h a ha).choose_spec n ?_⟩
  have le := Finset.le_sup (f:=bound) ha
  simpa [bound,ha] using le.trans_lt hn

theorem anchors_multiply {P Q : ℕ→Prop} (ap : Anchors P)
    (step : ∀ a, P a → ∃ L, ∀ p>L, Q (a*p)) (positive : ∀ a, P a → 0<a) :
    Anchors Q := by
  intro δ pos
  obtain ⟨A,ok,old⟩ := ap (δ/2) (by positivity)
  obtain ⟨L,all⟩ := uniform_bound fun a ha => step a (ok a ha)
  obtain ⟨S,pr,small⟩ := large_prime_cover (max L (A.sup id)) (δ:=δ/2) (by positivity)
  let T := (A×ˢS).image fun z => z.1*z.2
  refine ⟨T,?_,(old.union small).mono ?_⟩
  · intro x hx
    obtain ⟨⟨a,p⟩,mem,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hp⟩ := mem_product.mp mem
    exact all a ha p ((le_max_left ..).trans_lt (pr p hp).2)
  · intro k avoid
    by_contra! fail
    have ha : ¬ Avoid A k := fail.1
    have hp : ¬ Avoid S k := fail.2
    obtain ⟨a,ia,ak⟩ := Classical.not_not.mp ha
    obtain ⟨p,ip,pk⟩ := Classical.not_not.mp hp
    have lr : a<p := (Finset.le_sup (f:=id) ia).trans_lt ((le_max_right ..).trans_lt (pr p ip).2)
    have cop : p.Coprime a := (pr p ip).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (positive a (ok a ia)) lr)
    exact avoid ⟨a*p,mem_image.mpr ⟨(a,p),mem_product.mpr ⟨ia,ip⟩,rfl⟩,cop.symm.mul_dvd_of_dvd_of_dvd ak pk⟩

theorem anchors_finish {P Q : ℕ→Prop} (ap : Anchors P)
    (step : ∀ a, P a → ∃ L, ∀ m>L, Q (a*m)) :
    PeriodicNull (fun k => ¬Q k) := by
  intro δ pos
  obtain ⟨A,ok,small⟩ := ap (δ/2) (by positivity)
  obtain ⟨L,all⟩ := uniform_bound fun a ha => step a (ok a ha)
  apply (small.union (periodic_initial ((A.sup id)*L+1) (δ/2) (by positivity))).mono
  intro k bad
  by_cases miss : Avoid A k
  · exact Or.inl miss
  · right
    obtain ⟨a,ha,m,rfl⟩ := Classical.not_not.mp miss
    have bound : m≤L := by by_contra! e; exact bad (all a ha m e)
    exact Nat.lt_succ_of_le (Nat.mul_le_mul (Finset.le_sup (f:=id) ha) bound)

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.anchors_eventual
#print axioms Green51MultiplicativeRootSizes.uniform_bound
#print axioms Green51MultiplicativeRootSizes.anchors_multiply
#print axioms Green51MultiplicativeRootSizes.anchors_finish
