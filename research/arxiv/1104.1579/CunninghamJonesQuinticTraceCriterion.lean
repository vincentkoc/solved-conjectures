import Mathlib

/-! A trace criterion places exactly one root of a monic integral polynomial
outside the open unit disc. It is used for the Jones quintic resolvent. -/
namespace CunninghamChain.QuinticRunge
open Polynomial
noncomputable section
open scoped Classical

private def outer (z : ℂ) : Prop := 1 ≤ ‖z‖

private theorem trace_error (s : Multiset ℂ) (H : ℂ)
    (h : ∀ z ∈ s, outer z → ‖z-H‖ ≤ 1) :
    ‖s.sum - ((s.filter outer).card : ℂ)*H‖ ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have tail := ih (fun v hv => h v (Multiset.mem_cons_of_mem hv))
    by_cases hz : outer z
    · have step := h z (Multiset.mem_cons_self ..) hz
      simp only [Multiset.sum_cons, Multiset.filter_cons_of_pos _ hz, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one]
      rw [show z+s.sum-((s.filter outer).card+1:ℂ)*H =
        (s.sum-((s.filter outer).card:ℂ)*H)+(z-H) by ring]
      exact (norm_add_le _ _).trans (add_le_add tail step)
    · have step : ‖z‖ ≤ 1 := le_of_lt (lt_of_not_ge hz)
      simp only [Multiset.sum_cons, Multiset.filter_cons_of_neg _ hz, Multiset.card_cons,
        Nat.cast_add,Nat.cast_one]
      rw [show z+s.sum-((s.filter outer).card:ℂ)*H = (s.sum-((s.filter outer).card:ℂ)*H)+z by ring]
      exact (norm_add_le _ _).trans (add_le_add tail step)

private theorem small_prod {s : Multiset ℂ} (ne : s ≠ 0) (h : ∀ z ∈ s, ‖z‖ < 1) : ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self ..)
    have ht : ‖s.prod‖ ≤ 1 := by
      by_cases hs : s=0
      · simp [hs]
      · exact (ih hs (fun a ha => h a (Multiset.mem_cons_of_mem ha))).le
    rw [Multiset.prod_cons,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans_lt hz

private abbrev complexRoots (f : ℤ[X]) := (f.map (Int.castRingHom ℂ)).roots

private theorem outer_card_pos {f : ℤ[X]} (hf : f.Monic) (d : 0 < f.natDegree)
    (c : f.coeff 0 ≠ 0) : 0 < ((complexRoots f).filter outer).card := by
  let g := f.map (Int.castRingHom ℂ)
  have gm : g.Monic := hf.map _
  have hg : g.natDegree=f.natDegree := hf.natDegree_map _
  have n : g.roots ≠ 0 := by
    intro e
    have k := (IsAlgClosed.splits g).natDegree_eq_card_roots
    rw [e,Multiset.card_zero,hg] at k
    omega
  by_contra! empty
  have no : (g.roots.filter outer)=0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero empty)
  have allSmall (z : ℂ) (hz : z∈g.roots) : ‖z‖ < 1 := by
    by_contra! ge
    have : z∈g.roots.filter outer := Multiset.mem_filter.mpr ⟨hz,ge⟩
    simpa [no] using this
  have tiny := small_prod n allSmall
  have hc := congrArg (fun z : ℂ => ‖z‖) ((IsAlgClosed.splits g).coeff_zero_eq_prod_roots_of_monic gm)
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at hc
  change ‖(f.map (Int.castRingHom ℂ)).coeff 0‖ = _ at hc
  rw [coeff_map] at hc
  change ‖(f.coeff 0 : ℂ)‖ = _ at hc
  rw [Complex.norm_intCast,←Int.cast_abs] at hc
  have lo : (1:ℤ) ≤ |f.coeff 0| := by have := abs_pos.mpr c;omega
  have lr : (1:ℝ) ≤ (|f.coeff 0|:ℤ) := by exact_mod_cast lo
  linarith only [lr,hc,tiny]

theorem irreducible_of_dominant_trace {f : ℤ[X]} (fm : f.Monic) (d : 0 < f.natDegree)
    (c : f.coeff 0 ≠ 0) (H : ℂ) (trace : (complexRoots f).sum=H)
    (large : (f.natDegree:ℝ) < ‖H‖)
    (near : ∀ z∈complexRoots f,1≤‖z‖ → ‖z-H‖≤1) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply (fm.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
  refine fm.irreducible_iff_natDegree.mpr ⟨fun e => by simp [e] at d,?_⟩
  intro a b am bm prod
  by_contra! degrees
  have hprod : a.coeff 0*b.coeff 0≠0 := by simpa only [←Polynomial.mul_coeff_zero,prod] using c
  have ac := outer_card_pos am (Nat.pos_of_ne_zero degrees.1) (left_ne_zero_of_mul hprod)
  have bc := outer_card_pos bm (Nat.pos_of_ne_zero degrees.2) (right_ne_zero_of_mul hprod)
  have rs : complexRoots f=complexRoots a+complexRoots b := by
    simp only [complexRoots,←prod,Polynomial.map_mul]
    exact roots_mul (mul_ne_zero (am.map _).ne_zero (bm.map _).ne_zero)
  let k := ((complexRoots f).filter outer).card
  have hk : 2≤k := by
    simp only [k,rs,Multiset.filter_add,Multiset.card_add]
    omega
  have err := trace_error (complexRoots f) H near
  have card : (complexRoots f).card=f.natDegree :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (fm.natDegree_map _)
  change ‖(complexRoots f).sum-(k:ℂ)*H‖ ≤ _ at err
  rw [trace,card,show H-(k:ℂ)*H = -(((k:ℂ)-1)*H) by ring,norm_neg,norm_mul] at err
  have nr : ‖(k:ℂ)-1‖ = (k:ℝ)-1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by exact_mod_cast (show (0:ℤ)≤(k:ℤ)-1 by omega))]
  rw [nr] at err
  have kr : 2≤(k:ℝ) := by exact_mod_cast hk
  nlinarith only [err,large,mul_nonneg (show 0≤(k:ℝ)-2 by linarith) (norm_nonneg H)]

#print axioms irreducible_of_dominant_trace
end
end CunninghamChain.QuinticRunge
