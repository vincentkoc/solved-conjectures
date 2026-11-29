import Erdos722GlobalGaugeCosets

/-! # A filling preserved by the affine gauge is an offset coset on every block -/
namespace Erdos722.MaximalMotions
open Equiv Finset QuadCompletion FourPoint LatinFillings PathTransport
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

private theorem agrees_last {g : Gauge d} {B : (cubeRule d).blocks} (q : Quasigroup) (a b : Assignment) (ha : accepts q a)
    (eq : ∀ j, j≠3 → a j=b j) (last : sumAt g B a=sumAt g B b) : accepts q b := by
  have same : a=b := by
    funext j
    by_cases h : j=3
    · subst j
      let c (j : Symbol) := (g (siteOrder _ B j).val).symm
      change (∑ j, c j (a j))=∑ j, c j (b j) at last
      rw [Fin.sum_univ_four,Fin.sum_univ_four,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)] at last
      exact (c 3).injective (add_left_cancel last)
    · exact eq j h
  exact same ▸ ha

private theorem transfer_word (M : Matching (Cube d)) (a : AllFillings d) (g : Gauge d)
    (all : ∀ t, Gauged g t → Preserves M t a) (B : (cubeRule d).blocks) {v w : Assignment}
    (hv : accepts (a B) v) (eq : sumAt g B v=sumAt g B w) : accepts (a B) w := by
  let p (j : Symbol) := (siteOrder d B j).val
  have inj : Function.Injective p := fun i j h => (siteOrder d B).injective (Subtype.ext h)
  let delta (j : Symbol) := (g (p j)).symm (w j-v j)
  obtain ⟨u,hu,u0,u1,u2⟩ := affine_three_sites (x:=p 0) (y:=p 1) (z:=p 2)
    (fun e => (by decide : (0:Symbol)≠1) (inj e)) (fun e => (by decide : (0:Symbol)≠2) (inj e))
    (fun e => (by decide : (1:Symbol)≠2) (inj e)) (delta 0) (delta 1) (delta 2)
  let t (x : Cube d) := g x (u x)
  have tf : Gauged g t := ⟨u,hu,fun _ => rfl⟩
  have pres := (preserves_iff_local M a t).mp (all t tf) B v hv
  have same (j : Symbol) (hj : j≠3) : (v+localShift t B) j=w j := by
    have e : u (p j)=delta j := by fin_cases j <;> first | exact u0 | exact u1 | exact u2 | contradiction
    change v j+g (p j) (u (p j))=w j
    rw [e,show delta j=(g (p j)).symm (w j-v j) from rfl,AddEquiv.apply_symm_apply]
    abel
  have erased : sumAt g B (localShift t B)=0 := by
    rw [sumAt_section]
    have plain : (fun x => (g x).symm (t x))=u := funext fun x => (g x).symm_apply_apply _
    rw [plain]
    have h : u∈(blockGradient (cubeRule d)).ker := (gradient_kernel (cubeRule d)).symm ▸ (show u∈shifts (cubeRule d) from hu)
    exact congrFun (show blockGradient (cubeRule d) u=0 from h) B
  exact agrees_last (g:=g) (B:=B) (a B) _ _ pres same (by rw [sumAt_add,erased,add_zero,eq])

theorem filling_from_gauge (M : Matching (Cube d)) (a : AllFillings d) (g : Gauge d)
    (all : ∀ t, Gauged g t → Preserves M t a) : ∃ u, a=cosets g u := by
  choose v hv using fun B => accepted_exists (a B)
  let u (B : (cubeRule d).blocks) := sumAt g B (v B)
  refine ⟨u,funext fun B => graph_recovers (fun y => ?_)⟩
  let w (i : Symbol) := symbols.symm (y i)
  have back : (fun j => symbols (w j))=y := funext fun j => symbols.apply_symm_apply _
  rw [←back]
  change accepts (a B) w ↔ accepts (cosets g u B) w
  rw [accepts_coset]
  constructor
  · intro hw
    let q := cosets g u B
    let word (j : Symbol) := if j=3 then symbols.symm (q.val (symbols (w 0)) (symbols (w 1)) (symbols (w 2))) else w j
    have valid : accepts q word := by
      change q.val (symbols (word 0)) (symbols (word 1)) (symbols (word 2))=symbols (word 3)
      simp [word]
    have sum := (accepts_coset g u B word).mp valid
    have belongs := transfer_word M a g all B (hv B) sum.symm
    have last := coordinate_unique (a B) 3 hw belongs (fun j hj => by simp [word,hj])
    have id : w=word := funext fun j => by by_cases h : j=3; exact h ▸ last; simp [word,h]
    exact (congrArg (sumAt g B) id).trans sum
  · intro sum
    exact transfer_word M a g all B (hv B) sum.symm

#print axioms filling_from_gauge
end
end Erdos722.MaximalMotions
