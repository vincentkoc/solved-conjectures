import Green51PuncturedTraceBias

/-! # counting one or two trace constraints on a coefficient pair -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical

namespace Green51RandomCubicWindow

theorem fibre_identity {D : Type*} [Fintype D] (f : D → F) (c : F) :
    2*((univ.filter (fun x => f x=c)).card:ℤ) =
      Fintype.card D + sign c * ∑ x,sign (f x) := by
  classical
  have point : ∀ a b : F, 2*(if a=b then (1:ℤ) else 0)=1+sign b*sign a := by decide
  have h := Finset.sum_congr (s₁ := (univ : Finset D)) rfl (fun x _ => point (f x) c)
  simpa only [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ←sum_filter,Finset.sum_const] using h

theorem pair_identity {D : Type*} [Fintype D] (f g : D → F) (c : F) :
    4*((univ.filter (fun x => f x=c ∧ g x=c)).card:ℤ) =
      Fintype.card D + sign c*(∑ x,sign (f x)) + sign c*(∑ x,sign (g x)) +
        ∑ x,sign (f x+g x) := by
  classical
  have point : ∀ a b v : F, 4*(if a=v ∧ b=v then (1:ℤ) else 0) =
      1+sign v*sign a+sign v*sign b+sign (a+b) := by decide
  have h := Finset.sum_congr (s₁ := (univ : Finset D)) rfl (fun x _ => point (f x) (g x) c)
  simpa only [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ←sum_filter,Finset.sum_const] using h

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def traceValue (p : K×K) (x : Kˣ×K) : F :=
  Algebra.trace F K (p.1*x.2+p.2*(x.1:K))

private theorem chars (p : K×K) : (∑ x,sign (traceValue p x)) = charSum p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  rfl

theorem single_card (p : K×K) (nz : p.1≠0) (c : F) :
    2*((univ.filter (fun x => traceValue p x=c)).card:ℤ) = Fintype.card (Kˣ×K) := by
  rw [fibre_identity,chars,bias]
  simp [nz]

theorem pair_card_bound (p r : K×K) (np : p.1≠0) (nr : r.1≠0) (diff : p≠r) (c : F) :
    4*((univ.filter (fun x => traceValue p x=c ∧ traceValue r x=c)).card:ℤ) ≤ Fintype.card (Kˣ×K) := by
  have eq (x : Kˣ×K) : traceValue p x+traceValue r x=traceValue (p+r) x := by
    change Algebra.trace F K _+Algebra.trace F K _ = Algebra.trace F K _
    rw [←map_add]
    congr 1
    simp only [Prod.fst_add,Prod.snd_add]
    ring
  have distinct : (p+r).1≠0 ∨ (p+r).2≠0 := by
    by_contra! bad
    apply diff
    have same (x y : K) (xy : x+y=0) : x=y := by
      have h := congrArg (x+·) xy
      simpa only [←add_assoc,CharTwo.add_self_eq_zero,zero_add,add_zero] using h.symm
    exact Prod.ext (same _ _ bad.1) (same _ _ bad.2)
  rw [pair_identity,chars,chars]
  simp_rw [eq]
  rw [chars]
  have hh := bias_nonpos distinct
  simp [bias,np,nr] at * <;> linarith

end Green51RandomCubicWindow

#print axioms Green51RandomCubicWindow.fibre_identity
#print axioms Green51RandomCubicWindow.pair_identity
#print axioms Green51RandomCubicWindow.single_card
#print axioms Green51RandomCubicWindow.pair_card_bound
