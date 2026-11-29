import Green33SquareRootDeficitDensity
import Green33LeeLatticeCover
/-! Transfer the square-root density obstruction to size budgets and to
radius-two lattice covering dimensions whose canonical budget has a fixed odd squareclass. -/
namespace Green33SquareRootSieve
open Finset Filter Green33AbelianDefect
open scoped Classical Topology

noncomputable def rootBudgetCount (H a V b:ℕ):ℕ:=((range V).filter fun v=>budgetOccurs H (a*(v+b)^2)).card

/-- The same limit holds when a·v² is the allowed size budget, for every fixed multiplier a>0. -/
theorem squareclass_budget_density (H a:ℕ) (ap:0 < a) (b:ℕ→ℕ) :
    Tendsto (fun V:ℕ=>(rootBudgetCount H a V (b V):ℝ)/V) atTop (𝓝 0) := by
  have finite:Tendsto (fun V:ℕ=>((H+3:ℕ):ℝ)/V) atTop (𝓝 0):=tendsto_natCast_atTop_atTop.const_div_atTop _
  have cap:=(squareclass_density H a ap b).add finite
  rw [zero_add] at cap
  apply squeeze_zero (fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ cap
  intro V
  have sub:(range V).filter (fun v=>budgetOccurs H (a*(v+b V)^2))⊆
      (range V).filter (fun v=>occurs H (a*(v+b V)^2))∪range (H+3) := by
    intro v hv
    obtain ⟨idx,w⟩:=mem_filter.mp hv
    by_cases big:H+2 < a*(v+b V)^2
    · exact mem_union_left _ (mem_filter.mpr ⟨idx,(budget_iff big).mp w⟩)
    · have bound:v+b V ≤ a*(v+b V)^2:=(Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans (by simpa using Nat.mul_le_mul_right ((v+b V)^2) ap)
      exact mem_union_right _ (mem_range.mpr (by omega))
  have raw:=(card_le_card sub).trans (card_union_le ..)
  rw [card_range] at raw
  have lift:(rootBudgetCount H a V (b V):ℝ) ≤ (rootCount H a V (b V):ℝ)+((H+3:ℕ):ℝ):=by exact_mod_cast raw
  simpa only [Pi.add_apply,add_div] using div_le_div_of_nonneg_right lift (Nat.cast_nonneg (α:=ℝ) V)

noncomputable def rootLatticeCount (t e V b:ℕ):ℕ:=((range V).filter fun a=>latticeOccurs t (e+2*(2*e+1)*(a+b)*(a+b+1))).card

/-- For fixed covering surplus and fixed e, the indices a with an admissible
dimension n=e+2(2e+1)a(a+1) have upper Banach density zero. Here 2n+1=(2e+1)(2a+1)². The lattice predicate is literal
radius-two covering and finite subgroup index in the integer lattice. -/
theorem squareclass_dimension_density (t e:ℕ) (b:ℕ→ℕ) :
    Tendsto (fun V:ℕ=>(rootLatticeCount t e V (b V):ℝ)/V) atTop (𝓝 0) := by
  have grows:Tendsto (fun V:ℕ=>2*V) atTop atTop:=tendsto_atTop_mono (fun V=>show V ≤ 2*V by omega) tendsto_id
  have lim:=((squareclass_budget_density (2*t) (2*e+1) (by omega) (fun m=>2*b (m/2))).comp grows).const_mul 2
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ lim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with V vp
  simp only [Function.comp_apply, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have head:rootLatticeCount t e V (b V) ≤ rootBudgetCount (2*t) (2*e+1) (2*V) (2*b V) := by
    apply card_le_card_of_injOn (fun a:ℕ=>2*a+1)
    · intro a ha
      obtain ⟨idx,w⟩:=mem_filter.mp ha
      obtain ⟨G,g,f,d,gens,full,cap⟩:=lattice_implies_lee w
      let n:=e+2*(2*e+1)*(a+b V)*(a+b V+1)
      have size:2*n+1=(2*e+1)*(2*a+1+2*b V)^2:=by dsimp [n];ring
      have ord:(2*n+1)^2 ≤ 2*Fintype.card G+2*t:=by
        change 2*n^2+2*n+1 ≤ Fintype.card G+t at cap;nlinarith only [cap]
      have le:=leeOne_size gens
      have small:a < V:=mem_range.mp idx
      refine mem_filter.mpr ⟨mem_range.mpr (show 2*a+1 < 2*V by omega),?_⟩
      rw [←size]
      exact ⟨_,le,_,⟨G,g,f,d,leeOne gens,full,rfl,rfl,(Nat.pow_le_pow_left le 2).trans ord⟩,ord⟩
    · intro a _ b _ eq;change 2*a+1=2*b+1 at eq;omega
  have bd:(rootLatticeCount t e V (b V):ℝ) ≤ rootBudgetCount (2*t) (2*e+1) (2*V) (2*b V):=by exact_mod_cast head
  have pos:0 < (V:ℝ):=by exact_mod_cast vp
  change (rootLatticeCount t e V (b V):ℝ)/V ≤ 2*((rootBudgetCount (2*t) (2*e+1) (2*V) (2*b V):ℝ)/((2*V:ℕ):ℝ))
  push_cast;field_simp;linarith only [bd]

#print axioms squareclass_budget_density
#print axioms squareclass_dimension_density
end Green33SquareRootSieve
