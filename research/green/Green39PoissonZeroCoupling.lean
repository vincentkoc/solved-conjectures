import Green39PoissonZeroEquation

/-!
# A finite coupling bound for the probability of no marked event

Condition on a mark by applying a map to the sample. If its total mark count, after
removing the prescribed mark, agrees with the original count, the coupling has no error.
-/

open Real Finset Set
open scoped Classical

namespace Green39PoissonZeroCoupling

variable {Ω I : Type*} [DecidableEq I]

private theorem split_count (S E : Finset I) (sub : E⊆S) (a : ℝ) :
    (E.card:ℝ)*a=∑ i∈S, if i∈E then a else 0 := by
  rw [←sum_filter]
  have h : S.filter (·∈E)=E := by ext i;simp only [mem_filter];exact and_iff_right_of_imp fun hi => sub hi
  simp [h]

theorem estimate (W : Finset Ω) (S : Finset I) (w : Ω → ℝ) (prob : I → ℝ)
    (E : Ω → Finset I) (force : I → Ω → Ω)
    (wn : ∀ x∈W,0≤w x) (pn : ∀ i∈S,0≤prob i) (norm : ∑ x∈W,w x=1)
    (inside : ∀ x∈W,E x⊆S)
    (law : ∀ i∈S, ∀ f : Ω → ℝ, (∑ x∈W,w x*(if i∈E x then f x else 0))=
      prob i*(∑ x∈W,w x*f (force i x))) :
    let n := fun x => (E x).card
    |(∑ x∈W,w x*(if n x=0 then 1 else 0))-exp (-(∑ i∈S,prob i))| ≤
      ∑ i∈S,prob i*(∑ x∈W,w x*(if n x=n (force i x)-1 then 0 else 1)) := by
  intro n
  let μ := ∑ i∈S,prob i
  let g (t : ℝ) := ∑ x∈W,w x*(1-t)^(n x)
  let v (t : ℝ) := -(∑ x∈W,w x*((n x:ℝ)*(1-t)^(n x-1)))
  have moment (f : Ω → ℝ) : (∑ x∈W,w x*((n x:ℝ)*f x))=
      ∑ i∈S,prob i*(∑ x∈W,w x*f (force i x)) := by
    calc
      _ = ∑ x∈W,∑ i∈S,w x*(if i∈E x then f x else 0) := by
        apply sum_congr rfl;intro x hx
        rw [←mul_sum,←split_count S (E x) (inside x hx)]
      _ = _ := by rw [sum_comm];exact sum_congr rfl (fun i hi => law i hi f)
  have smooth (t : ℝ) : HasDerivAt g (v t) t := by
    have h (x) : HasDerivAt (fun t : ℝ => w x*(1-t)^(n x))
        (-(w x*((n x:ℝ)*(1-t)^(n x-1)))) t := by
      have a := ((((hasDerivAt_id t).const_sub 1).pow (n x)).const_mul (w x))
      rw [show -(w x*((n x:ℝ)*(1-t)^(n x-1)))=w x*((n x:ℝ)*(1-t)^(n x-1)*(-1)) by ring]
      exact a
    have hh := HasDerivAt.fun_sum (u:=W) (fun x _ => h x)
    simpa only [sum_neg_distrib] using hh
  have start : g 0=1 := by simpa [g] using norm
  have at_one : g 1=∑ x∈W,w x*(if n x=0 then 1 else 0) := by simp [g,zero_pow_eq]
  rw [←at_one]
  apply Green39PoissonZeroEquation.endpoint (g:=g) (v:=v) (sum_nonneg pn) start (fun t _ => smooth t)
  intro t ht
  let L := fun x => (1-t)^(n x)
  let H := fun x => (1-t)^(n x-1)
  have id : v t+μ*g t=∑ i∈S,prob i*(∑ x∈W,w x*(L x-H (force i x))) := by
    simp only [mul_sub,sum_sub_distrib]
    rw [←sum_mul,←moment H]
    change -_+_= _-_
    ring
  change |v t+μ*g t|≤_
  rw [id]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul,abs_of_nonneg (pn i hi)]
  apply mul_le_mul_of_nonneg_left _ (pn i hi)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul,abs_of_nonneg (wn x hx)]
  apply mul_le_mul_of_nonneg_left _ (wn x hx)
  have nonneg : 0≤1-t := sub_nonneg.mpr ht.2
  have small : 1-t≤1 := sub_le_self _ ht.1
  by_cases eq : n x=n (force i x)-1
  · simp [L,H,eq]
  · rw [if_neg eq]
    apply abs_le.mpr
    dsimp [L,H]
    constructor
    · linarith only [pow_nonneg nonneg (n x),(show (1-t)^(n (force i x)-1)≤1 from pow_le_one₀ nonneg small)]
    · linarith only [pow_nonneg nonneg (n (force i x)-1),(show (1-t)^(n x)≤1 from pow_le_one₀ nonneg small)]

#print axioms estimate

end Green39PoissonZeroCoupling
