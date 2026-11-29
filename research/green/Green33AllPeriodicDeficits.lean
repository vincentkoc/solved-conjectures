import Green33MooreQuadraticCertificate
import Green33PeriodicLeeCovering
/-! Unconditional upper Buck density zero at every bounded deficit,
including the exact Moore order, for arbitrary finite abelian groups. -/
namespace Green33MooreOrbit
open Finset Green33OrderSieve Green33AbelianDefect Green33PeriodicDeficit Green33PerfectCayley
open scoped Classical

private theorem one_root_periodic {p : ℕ} (prime:p.Prime) (cls:p%8=5) :
    ∃ a:ZMod p, PeriodicNull (fun k=>equalitySize k ∧ (k:ZMod p)=a) := by
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨s,odd,size,quart,a,sq,root⟩:=selected_root cls
  let L:=(3*p+1)^2
  let C:ℤ:=3*p*(1+4*p)
  let U:=(Icc (-(2*(p:ℤ))) (2*p)).erase 0
  let E:=Icc (-C) C
  let hit (u e:ℤ) (k:ℕ):Prop:=∃ z:ℤ,z^2=(k:ℤ)*u^2+e
  have null:=PeriodicNull.finite_union U (fun u k=>∃ e∈E,hit u e k) (by
    intro u hu; exact PeriodicNull.finite_union E (hit u) (fun e _=>quadratic_periodic u e (mem_erase.mp hu).1))
  refine ⟨a,((periodic_initial L).union null).mono ?_⟩
  rintro k ⟨⟨n,rfl,cayley⟩,res⟩
  by_cases small:2*n+1<L
  · exact Or.inl small
  obtain ⟨u,z,e,non,cap,eq,b⟩:=moore_quadratic s odd size quart a sq root n cayley res (le_of_not_gt small)
  exact Or.inr ⟨u,mem_erase.mpr ⟨non,mem_Icc.mpr (abs_le.mp cap)⟩,e,mem_Icc.mpr (abs_le.mp b),z,eq⟩

/-- Perfect abelian Cayley budgets lie in periodic sets of arbitrarily
small density. The proof uses a selected root at primes five modulo eight. -/
theorem moore_periodic : PeriodicNull equalitySize := by
  intro ε ep
  obtain ⟨S,ok,thin⟩:=sparse_period_class (M:=8) 5 (by decide) (show 0<ε/4 by positivity)
  have pick (p:ℕ) (hp:p∈S) : ∃ a:ZMod p,PeriodicNull (fun k=>equalitySize k ∧ (k:ZMod p)=a) :=
    one_root_periodic (ok p hp).1 (ok p hp).2
  let a (p:ℕ):ZMod p:=if hp:p∈S then (pick p hp).choose else 0
  have null:=PeriodicNull.finite_union S (fun p k=>equalitySize k ∧ (k:ZMod p)=a p)
    (by intro p hp; simpa only [a,dif_pos hp] using (pick p hp).choose_spec)
  let keep (k:ℕ):Prop:=∀ p∈S,(k:ZMod p)≠a p
  let v (p:ℕ):ℕ:=(-a p).val
  obtain ⟨b,shift⟩:=coprime_shift S (fun p hp=>(ok p hp).1) v keep (by
    intro k good p hp eq
    have : NeZero p:=⟨(ok p hp).1.ne_zero⟩
    exact good p hp (by simpa only [v,ZMod.natCast_zmod_val,neg_neg] using eq))
  have pos:0<period S:=prod_pos (fun p hp=>(ok p hp).1.pos)
  obtain ⟨B,count,cov⟩:=reduced_cover keep (period S) b pos shift
  have residue:coverAt keep (ε/2):=by
    refine ⟨period S,pos,B,?_,cov⟩
    have c:(B.card:ℝ)≤2*(period S).totient:=by exact_mod_cast count
    linarith only [c,thin]
  apply ((null (ε/2) (by positivity)).union residue).mono
  intro k yes
  by_cases witness:∃ p∈S,(k:ZMod p)=a p
  · obtain ⟨p,hp,res⟩:=witness
    exact Or.inl ⟨p,hp,yes,res⟩
  · exact Or.inr (fun p hp eq=>witness ⟨p,hp,eq⟩)

/-- The bounded-deficit size budgets, allowing any finite abelian group,
have upper Buck density zero. -/
theorem all_budgets_periodic (H:ℕ) : PeriodicNull (budgetOccurs H) :=
  (budget_periodic_iff_perfect H).mpr moore_periodic

theorem all_sizes_periodic (H:ℕ) : PeriodicNull (occurs H) :=
  (periodic_iff_perfect H).mpr moore_periodic

/-- Dimensions of radius-two lattice covers with any fixed additive
surplus, including zero, have upper Buck density zero. -/
theorem all_lattices_periodic (t:ℕ) : PeriodicNull (latticeOccurs t) := by
  apply (all_budgets_periodic (2*t)).odd_preimage.mono
  intro n h
  obtain ⟨G,g,f,d,gens,full,cap⟩:=lattice_implies_lee h
  have ord:(2*n+1)^2≤2*Fintype.card G+2*t:=by nlinarith only [cap]
  have le:=leeOne_size gens
  exact ⟨_,le,_,⟨G,g,f,d,leeOne gens,full,rfl,rfl,(Nat.pow_le_pow_left le 2).trans ord⟩,ord⟩

#print axioms moore_periodic
#print axioms all_budgets_periodic
#print axioms all_sizes_periodic
#print axioms all_lattices_periodic
end Green33MooreOrbit
