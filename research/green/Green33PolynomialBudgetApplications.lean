import Green33LowerDegreeSquareBudgets
import Green33LeeLatticeCover

/-! Polynomial size budgets and polynomial dimensions of radius-two Lee covers. -/
namespace Green33PolynomialBudgets
open Finset Filter Polynomial Green33AbelianDefect
open scoped Classical Topology

/-- Raising the size budget above the actual cardinality can only add finitely
many root indices at fixed deficit. The bound is uniform in the window start. -/
theorem polynomial_budget_iff (A:ℕ[X]) (ad:0<A.natDegree) (H:ℕ) :
    zeroDensity (fun h n=>budgetOccurs h (A.eval n)) H ↔
      zeroDensity (fun h n=>occurs h (A.eval n)) H := by
  constructor
  · intro rare
    apply rare.mono
    rintro n ⟨q,w⟩
    refine ⟨_,le_rfl,q,w,?_⟩
    obtain ⟨G,g,f,d,X,full,size,order,lo⟩:=w
    exact lo
  intro rare b
  have small:Tendsto (fun V:ℕ=>((H+3:ℕ):ℝ)/(V:ℝ)) atTop (𝓝 0):=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have lim:=(rare b).add small
  rw [zero_add] at lim
  apply squeeze_zero (fun V=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ lim
  intro V
  have sub:(range V).filter (fun i=>budgetOccurs H (A.eval (b V+i))) ⊆
      (range V).filter (fun i=>occurs H (A.eval (b V+i))) ∪ range (H+3) := by
    intro i hi
    obtain ⟨idx,w⟩:=mem_filter.mp hi
    by_cases h:H+2<A.eval (b V+i)
    · exact mem_union_left _ (mem_filter.mpr ⟨idx,(budget_iff h).mp w⟩)
    · have lower: b V+i≤A.eval (b V+i):=(Nat.le_self_pow ad.ne' _).trans
        (power_le_eval A (by intro e;simp [e] at ad) _)
      exact mem_union_right _ (mem_range.mpr (by omega))
  have size:=(card_le_card sub).trans (card_union_le ..)
  rw [card_range] at size
  have lift:(hitCount (fun h n=>budgetOccurs h (A.eval n)) H (b V) V:ℝ)≤
      (hitCount (fun h n=>occurs h (A.eval n)) H (b V) V:ℝ)+((H+3:ℕ):ℝ):=by exact_mod_cast size
  simpa only [Pi.add_apply,add_div] using div_le_div_of_nonneg_right lift (Nat.cast_nonneg (α:=ℝ) V)

/-- For any natural-coefficient polynomial dimension A,
a density obstruction for budgets 2A+1 also obstructs Lee lattice covers. -/
theorem lee_of_polynomial_budget (A:ℕ[X]) (t:ℕ)
    (rare:zeroDensity (fun h n=>budgetOccurs h (2*A.eval n+1)) (2*t)) :
    zeroDensity (fun _ n=>latticeOccurs t (A.eval n)) t := by
  intro b
  apply squeeze_zero (fun V=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ (rare b)
  intro V
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have sub:(range V).filter (fun i=>latticeOccurs t (A.eval (b V+i)))⊆
      (range V).filter (fun i=>budgetOccurs (2*t) (2*A.eval (b V+i)+1)):=by
    intro i hi
    obtain ⟨idx,cover⟩:=mem_filter.mp hi
    obtain ⟨G,ag,ft,de,g,full,cap⟩:=lattice_implies_lee cover
    let n:=A.eval (b V+i)
    have size:(leeOne g).card≤2*n+1:=leeOne_size g
    have budget:(2*n+1)^2≤2*Fintype.card G+2*t:=by dsimp [n];nlinarith only [cap]
    exact mem_filter.mpr ⟨idx,_,size,_,⟨G,ag,ft,de,leeOne g,full,rfl,rfl,(Nat.pow_le_pow_left size 2).trans budget⟩,budget⟩
  exact_mod_cast card_le_card sub

/-- The same sub-root perturbation criterion applies to the dimension of
a lattice covering by radius-two Lee balls, at every fixed covering surplus. -/
theorem perturbed_lee_density (A P:ℕ[X]) (ad:0<A.natDegree) (pd:0<P.natDegree) (a t:ℕ) (ap:0<a)
    (D:ℕ→ℕ) (upper:∀ n,A.eval n≤a*(P.eval n)^2+D n) (lower:∀ n,a*(P.eval n)^2≤A.eval n+D n)
    (tiny:Tendsto (fun n:ℕ=>(D n:ℝ)/((P.eval n:ℕ):ℝ)) atTop (𝓝 0)) :
    zeroDensity (fun _ n=>latticeOccurs t (A.eval n)) t := by
  let B:ℕ[X]:=C 2*A+C 1
  have bd:0<B.natDegree:=by
    dsimp [B];rw [natDegree_add_C,natDegree_C_mul (by decide : (2:ℕ)≠0)];exact ad
  have ev (n:ℕ):B.eval n=2*A.eval n+1:=by simp [B]
  have grow:Tendsto (fun n:ℕ=>P.eval n) atTop atTop:=tendsto_atTop_mono
    (fun n=>(Nat.le_self_pow pd.ne' _).trans (power_le_eval P (by intro eq;simp [eq] at pd) n)) tendsto_id
  have real:Tendsto (fun n:ℕ=>((P.eval n:ℕ):ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp grow
  have err:Tendsto (fun n:ℕ=>((2*D n+1:ℕ):ℝ)/((P.eval n:ℕ):ℝ)) atTop (𝓝 0):=by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,add_div,mul_div_assoc,
      Pi.add_apply,Pi.mul_apply,two_mul,add_zero,zero_add] using (tiny.const_mul 2).add (real.const_div_atTop 1)
  have rare:=perturbed_polynomial_density B P bd pd (2*a) (2*t) (by omega) (fun n=>2*D n+1)
    (by intro n;rw [ev];nlinarith only [upper n]) (by intro n;rw [ev];nlinarith only [lower n]) err
  apply lee_of_polynomial_budget A t
  simpa only [ev] using (polynomial_budget_iff B bd (2*t)).mpr rare

#print axioms polynomial_budget_iff
#print axioms lee_of_polynomial_budget
#print axioms perturbed_lee_density
end Green33PolynomialBudgets
