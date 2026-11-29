import Green33AbelianDefectBudgets

/-! Rewrite the density obstruction in the dimension parameter for
radius-two Lee covers of arbitrary finite abelian quotients. -/
namespace Green33AbelianDefect
open Finset Filter
open scoped Classical Pointwise Topology

/-- Image of the integer Lee ball of radius one under the map determined
by the coordinate generators. Collisions and involutions are allowed. -/
def leeOne {G:Type*} [AddCommGroup G] [DecidableEq G] {n:ℕ} (g:Fin n→G):Finset G :=
  insert 0 ((univ.image g)∪(univ.image fun i=> -g i))

theorem leeOne_size {G:Type*} [AddCommGroup G] [DecidableEq G] {n:ℕ} (g:Fin n→G) :
    (leeOne g).card≤2*n+1 := by
  have a:=(card_image_le (s:=univ) (f:=g))
  have b:=(card_image_le (s:=univ) (f:=fun i=> -g i))
  simp only [card_univ,Fintype.card_fin] at a b
  have u:=card_union_le (univ.image g) (univ.image fun i=> -g i)
  have v:=card_insert_le 0 ((univ.image g)∪(univ.image fun i=> -g i))
  unfold leeOne
  omega

/-- All group elements are images of vectors of Lee weight at most two,
and the Lee ball has at most t more vectors than there are elements. -/
def leeOccurs (t n:ℕ):Prop:=
  ∃ (G:Type) (_:AddCommGroup G) (_:Fintype G) (_:DecidableEq G) (g:Fin n→G),
    leeOne g+leeOne g=univ ∧ 2*n^2+2*n+1≤Fintype.card G+t

noncomputable def leeCount (t K:ℕ):ℕ:=((range K).filter (leeOccurs t)).card

/-- For each fixed covering surplus, eligible radius-two Lee dimensions
have natural density zero. -/
theorem lee_density (t:ℕ):
    Tendsto (fun K:ℕ=>(leeCount t K:ℝ)/K) atTop (𝓝 0) := by
  have grows:Tendsto (fun K:ℕ=>2*K) atTop atTop :=
    tendsto_atTop_mono (fun K=>show K≤2*K by omega) tendsto_id
  have lim:=(budget_density_zero (2*t)).comp grows
  have lim':=lim.const_mul 2
  rw [mul_zero] at lim'
  apply squeeze_zero' (Eventually.of_forall fun K=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ lim'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with K pos
  have bound:leeCount t K≤budgetCount (2*t) (2*K) := by
    apply card_le_card_of_injOn (fun n=>2*n+1)
    · intro n hn
      obtain ⟨idx,G,ag,ft,de,g,full,cap⟩:=mem_filter.mp hn
      have small:n<K:=mem_range.mp idx
      have ksq:(2*n+1)^2≤2*Fintype.card G+2*t := by nlinarith only [cap]
      have le:=leeOne_size g
      exact mem_filter.mpr ⟨mem_range.mpr (show 2*n+1<2*K by omega),_,le,_,⟨G,ag,ft,de,leeOne g,full,rfl,rfl,
        (Nat.pow_le_pow_left le 2).trans ksq⟩,ksq⟩
    · intro n _ m _ eq;change 2*n+1=2*m+1 at eq;omega
  have realBound:(leeCount t K:ℝ)≤budgetCount (2*t) (2*K) := by exact_mod_cast bound
  have kr:(0:ℝ)<K := by exact_mod_cast pos
  change (leeCount t K:ℝ)/K≤2*((budgetCount (2*t) (2*K):ℝ)/((2*K:ℕ):ℝ))
  push_cast
  field_simp
  linarith only [realBound]

#print axioms leeOne_size
#print axioms lee_density
end Green33AbelianDefect
