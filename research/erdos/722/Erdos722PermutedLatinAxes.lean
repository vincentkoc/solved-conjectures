import Erdos722PairDirectionNormalForm

/-! # Permuting the four coordinate positions of a Latin cube graph -/
namespace Erdos722.FourSymbolTranslations
open Equiv Function LatinFillings
open scoped Classical
noncomputable section

private abbrev Law := {L : Word → Prop // ∀ j : S, ∀ x : Word, ∃! y, L (update x j y)}

private def table (L : Law) (a b c : S) : S := (L.prop 3 ![a,b,c,0]).choose

private theorem table_spec (L : Law) (x : Word) : table L (x 0) (x 1) (x 2)=x 3 ↔ L.val x := by
  have hx : update (![x 0,x 1,x 2,0] : Word) 3 (x 3)=x := by
    funext j
    fin_cases j <;> rfl
  have h := (L.prop 3 ![x 0,x 1,x 2,0]).choose_spec
  change _ ∧ ∀ y, _ → y=table L (x 0) (x 1) (x 2) at h
  constructor
  · intro eq
    have h' := h.1
    change L.val (update (![x 0,x 1,x 2,0] : Word) 3 (table L (x 0) (x 1) (x 2))) at h'
    rwa [eq,hx] at h'
  · intro h'
    exact (h.2 _ (hx.symm ▸ h')).symm

private theorem one_coordinate (L : Law) (i : S) {x y : Word} (hx : L.val x) (hy : L.val y)
    (agree : ∀ j, j≠i → x j=y j) : x i=y i := by
  have eq : update x i (y i)=y := by
    funext j
    by_cases h : j=i
    · subst j; exact update_self ..
    · exact (update_of_ne h ..).trans (agree j h)
  obtain ⟨_,_,uniq⟩ := L.prop i x
  have shifted : L.val (update x i (y i)) := by rw [eq];exact hy
  exact (uniq (x i) (by simpa using hx)).trans (uniq (y i) shifted).symm

private theorem accepted (L : Law) (a b c : S) : L.val ![a,b,c,table L a b c] :=
  (table_spec L _).mp rfl

private theorem latin_of_graph (f : LatinFillings.Table) (L : Law)
    (valid : ∀ a b c, L.val ![a,b,c,f a b c]) : Latin f := by
  refine ⟨?_,?_,?_⟩
  · intro b c i j e
    apply one_coordinate L 0 (valid i b c) (valid j b c)
    intro k hk
    fin_cases k <;> first | rfl | exact e | exact False.elim (hk rfl)
  · intro a c i j e
    apply one_coordinate L 1 (valid a i c) (valid a j c)
    intro k hk
    fin_cases k <;> first | rfl | exact e | exact False.elim (hk rfl)
  · intro a b i j e
    apply one_coordinate L 2 (valid a b i) (valid a b j)
    intro k hk
    fin_cases k <;> first | rfl | exact e | exact False.elim (hk rfl)

private def ofLaw (L : Law) : Quasigroup := ⟨table L,latin_of_graph _ L (accepted L)⟩

private def permutedLaw (π : Perm S) (q : Quasigroup) : Law :=
  ⟨fun x => graph q (x ∘ π),fun j x => by
    have upd (y : S) : update x j y ∘ π=update (x ∘ π) (π.symm j) y := by
      funext i
      by_cases h : i=π.symm j
      · subst i; simp
      · have ne : π i≠j := fun eq => h (π.eq_symm_apply.mpr eq)
        simp [Function.comp_apply,update_of_ne,ne,h]
    simp only [upd]
    exact graph_complete q _ _⟩

/-- A permutation of positions may exchange an input with the output. -/
def permuteAxes (π : Perm S) (q : Quasigroup) : Quasigroup := ofLaw (permutedLaw π q)

theorem graph_permute (π : Perm S) (q : Quasigroup) (x : Word) :
    graph (permuteAxes π q) x ↔ graph q (x ∘ π) := table_spec (permutedLaw π q) x

def axesEquiv (π : Perm S) : Perm Quasigroup where
  toFun := permuteAxes π
  invFun := permuteAxes π.symm
  left_inv q := graph_recovers fun x => by simp only [graph_permute,Function.comp_assoc];simp
  right_inv q := graph_recovers fun x => by simp only [graph_permute,Function.comp_assoc];simp

theorem permute_fixed_iff (π : Perm S) (u : Word) (q : Quasigroup) :
    ShiftFixed (u ∘ π.symm) (permuteAxes π q) ↔ ShiftFixed u q := by
  constructor
  · intro h x hx
    have mem : graph (permuteAxes π q) (x ∘ π.symm) :=
      (graph_permute ..).mpr (by simpa [Function.comp_assoc] using hx)
    have out := (graph_permute ..).mp (h _ mem)
    simpa [Function.comp_def] using out
  · intro h x hx
    apply (graph_permute ..).mpr
    have out := h _ ((graph_permute ..).mp hx)
    simpa [Function.comp_def] using out

theorem joint_axes_congr (π : Perm S) (u v : Word) :
    Nat.card (jointFixed (u ∘ π.symm) (v ∘ π.symm))=Nat.card (jointFixed u v) := by
  symm
  apply Nat.card_congr
  exact (axesEquiv π).subtypeEquiv fun q =>
    and_congr (permute_fixed_iff π u q).symm (permute_fixed_iff π v q).symm

#print axioms permuteAxes
#print axioms graph_permute
#print axioms axesEquiv
#print axioms permute_fixed_iff
#print axioms joint_axes_congr
end
end Erdos722.FourSymbolTranslations
