import Green33RobustLayers
import Green33ReflectionRigidity
/-! Three-layer robust bases in an arbitrary finite abelian extension of a cyclic group of order three. -/
open Finset
namespace Green33RobustThirds

/-- A mixed row needs the product of its two layer sizes to be at least q.
Either three mixed rows already cost k² ≥ 9q, or a full diagonal is small
enough to recover a basis in the kernel. -/
theorem budget_alternatives (q k:ℝ) (u:ZMod 3→ℝ) (D:ZMod 3→Prop)
    (nonneg:∀ c,0≤u c) (sum:k=u 0+u 1+u 2)
    (rows:∀ c,D c ∨ q≤u (c+1)*u (c-1)) :
    9*q≤k^2 ∨ ∃ c,D c ∧ (2*u c≤k ∨ 2*q+(u c)^2≤u c*k) := by
  let a:=u 0
  let b:=u 1
  let d:=u 2
  have h0:D 0 ∨ q≤b*d := by
    simpa only [zero_add,show (0:ZMod 3)-1=2 by decide,b,d] using rows 0
  have h1:D 1 ∨ q≤d*a := by
    simpa only [show (1:ZMod 3)+1=2 by decide,sub_self,a,d] using rows 1
  have h2:D 2 ∨ q≤a*b := by
    simpa only [show (2:ZMod 3)+1=0 by decide,show (2:ZMod 3)-1=1 by decide,a,b] using rows 2
  have total:k=a+b+d:=sum
  have na:0≤a:=nonneg 0
  have nb:0≤b:=nonneg 1
  have nd:0≤d:=nonneg 2
  have two (i j:ZMod 3) (hi:D i) (hj:D j) (pair:u i+u j≤k) :
      ∃ c,D c ∧ (2*u c≤k ∨ 2*q+(u c)^2≤u c*k) := by
    by_cases small:2*u i≤k
    · exact ⟨i,hi,Or.inl small⟩
    · exact ⟨j,hj,Or.inl (by linarith)⟩
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact Or.inr (two 0 1 h0 h1 (by change a+b≤k;linarith))
  · exact Or.inr (two 0 1 h0 h1 (by change a+b≤k;linarith))
  · exact Or.inr (two 0 2 h0 h2 (by change a+d≤k;linarith))
  · exact Or.inr ⟨0,h0,Or.inr (by change 2*q+a^2≤a*k;rw [total];nlinarith)⟩
  · exact Or.inr (two 1 2 h1 h2 (by change b+d≤k;linarith))
  · exact Or.inr ⟨1,h1,Or.inr (by change 2*q+b^2≤b*k;rw [total];nlinarith)⟩
  · exact Or.inr ⟨2,h2,Or.inr (by change 2*q+d^2≤d*k;rw [total];nlinarith)⟩
  · left
    rw [total]
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-d),sq_nonneg (a-d)]
#print axioms budget_alternatives

open Green33RobustLayers Green33ReflectionRigidity
open scoped Pointwise
variable {H:Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]

private theorem sum_three {R:Type*} [AddCommMonoid R] (f:ZMod 3→R) :
    ∑ c:ZMod 3,f c=f 0+f 1+f 2 := by
  change ∑ c:Fin 3,f c=_
  exact Fin.sum_univ_three _

/-- If the three layers always cover, their total size obeys the finite
lower bound. Below the three-mixed-row threshold one diagonal itself covers
the kernel, with an explicit upper bound on its size. -/
theorem robust_estimates (π:H→+ZMod 3) (onto:Function.Surjective π) (s:ZMod 3→H)
    (right:Function.RightInverse s π) (T:Finset H) (robust:Robust (m:=3) π T) :
    8*Fintype.card π.ker≤T.card^2+8 ∧
      ((T.card:ℝ)^2<9*Fintype.card π.ker →
       ∃ c:ZMod 3, piece π s T c+piece π s T c=univ ∧
         2*((piece π s T c).card:ℝ)≤T.card+Real.sqrt ((T.card:ℝ)^2-8*Fintype.card π.ker)) := by
  let B:=piece π s T
  let u (c:ZMod 3):ℝ:=(B c).card
  let q:ℝ:=Fintype.card π.ker
  let k:ℝ:=T.card
  let D (c:ZMod 3) := B c+B c=univ
  have nn (c:ZMod 3):0≤u c:=by dsimp [u];positivity
  have total:k=u 0+u 1+u 2:=by
    have count:=piece_total π s right T
    rw [sum_three] at count
    dsimp only [k,u,B]
    exact_mod_cast count.symm
  have rows (c:ZMod 3):D c ∨ q≤u (c+1)*u (c-1):=by
    rcases (thirds_iff π onto s right T).mp robust c with h|h
    · exact Or.inl h
    · right
      have card: (B (c+1)+B (c-1)).card≤(B (c+1)).card*(B (c-1)).card:=card_add_le
      rw [show B (c+1)+B (c-1)=univ from h,card_univ] at card
      dsimp only [q,u]
      exact_mod_cast card
  have nk:0≤k:=by dsimp [k];positivity
  have nq:0≤q:=by dsimp [q];positivity
  rcases budget_alternatives q k u D nn total rows with many|⟨c,full,h⟩
  · have bound:8*q≤k^2+8:=by linarith
    exact ⟨by dsimp only [q,k] at bound;exact_mod_cast bound,fun small => (not_lt_of_ge many small).elim⟩
  · have basis:2*q≤(u c)^2+2:=by dsimp only [q,u];exact_mod_cast order_bound (B c) full
    have root:=Real.sqrt_nonneg (k^2-8*q)
    rcases h with half|cross
    · have sq:(2*u c)^2≤k^2:=pow_le_pow_left₀ (by positivity) half 2
      have bound:8*q≤k^2+8:=by nlinarith
      exact ⟨by dsimp only [q,k] at bound;exact_mod_cast bound,fun _=>⟨c,full,by change 2*u c≤k+_;linarith⟩⟩
    · have disc:0≤k^2-8*q:=by nlinarith [sq_nonneg (2*u c-k)]
      have bound:8*q≤k^2+8:=by linarith
      have small:2*u c-k≤Real.sqrt (k^2-8*q):=by
        rcases le_total (2*u c-k) 0 with neg|pos
        · exact neg.trans root
        · apply (Real.le_sqrt pos disc).mpr
          nlinarith
      exact ⟨by dsimp only [q,k] at bound;exact_mod_cast bound,fun _=>⟨c,full,by change 2*u c≤k+_;linarith⟩⟩
#print axioms robust_estimates

/-- Copying a kernel basis into two quotient layers makes a basis that
survives every independent shift of the three layers. -/
theorem two_copies (π:H→+ZMod 3) (onto:Function.Surjective π) (s:ZMod 3→H)
    (right:Function.RightInverse s π) (B:Finset π.ker) (full:B+B=univ) :
    ∃ T:Finset H, Robust (m:=3) π T ∧ T.card=2*B.card := by
  classical
  let F (c:ZMod 3):Finset π.ker:=if c=2 then ∅ else B
  let T:=assemble π s right F
  have recover (c:ZMod 3):piece π s T c=F c:=piece_assemble π s right F c
  have zero:F 0=B:=if_neg (by decide)
  have one:F 1=B:=if_neg (by decide)
  have two:F 2=∅:=if_pos rfl
  refine ⟨T,(thirds_iff π onto s right T).mpr ?_,?_⟩
  · intro c
    by_cases c2:c=2
    · subst c
      right
      rw [show (2:ZMod 3)+1=0 by decide,show (2:ZMod 3)-1=1 by decide,recover,recover,zero,one,full]
    · left
      rw [recover,show F c=B from if_neg c2,full]
  · have total:=piece_total π s right T
    rw [sum_three,recover,recover,recover,zero,one,two,card_empty] at total
    omega
#print axioms two_copies

end Green33RobustThirds
