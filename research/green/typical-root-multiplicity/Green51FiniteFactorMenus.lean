import Green51ArbitraryMultiplierStep
import Green51RootSizeReadouts

/-! # Finite sets of simultaneous fibre sizes and the cardinalities they distinguish -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

open Finset Green51OneHoleRoots Green51FibreGraphs Green50Downsets Green51NestedRootSizes Green51BoundaryPairs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def Menu (B : Finset V) (u : V) (I : Finset ℕ) := ∀ c∈I, ∃ d, Split B u c d

theorem fibre_bounds {B : Finset V} {u : V} {c d : ℕ} (nz : u≠0)
    (hole : B+B=univ.erase u) (s : Split B u c d) : 0<c ∧ 0<d ∧ c*d=B.card := by
  obtain ⟨A,sq,_,h0,h1⟩ := split_root nz hole s
  have eq := root_card_product nz hole sq
  rw [h0,h1] at eq
  obtain ⟨C,D,zc,zd,cc,dd,_,_⟩ := s
  exact ⟨cc ▸ card_pos.mpr ⟨0,zc⟩,dd ▸ card_pos.mpr ⟨0,zd⟩,eq⟩

theorem opposite_sizes {B : Finset V} {u : V} {I : Finset ℕ} (menu : Menu B u I) :
    ∃ f : ℕ→ℕ, ∀ c∈I, Split B u c (f c) := by
  classical
  exact ⟨fun c => if h : c∈I then (menu c h).choose else 0,fun c hc => by
    simpa only [dif_pos hc] using (menu c hc).choose_spec⟩

theorem doubled_menu {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V'] [Fintype V'] [DecidableEq V']
    {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u) {I : Finset ℕ}
    (menu : Menu B u I) {B' : Finset V'} {u' : V'} {m : ℕ} (big : B.card < m)
    (lift : ∀ c d, Split B u c d → Split B' u' c (d*m) ∧ Split B' u' (c*m) d) :
    ∃ J : Finset ℕ, J.card=2*I.card ∧ Menu B' u' J := by
  let J := I.image fun c => c*m
  have hm : 0 < m := by omega
  have sep : Disjoint I J := by
    rw [disjoint_left]
    intro c hc hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨y,sy⟩ := menu x hx
    obtain ⟨d,sd⟩ := menu (x*m) hc
    obtain ⟨xp,_,_⟩ := fibre_bounds nz hole sy
    obtain ⟨_,dp,eq⟩ := fibre_bounds nz hole sd
    have cm : m≤x*m := Nat.le_mul_of_pos_left _ xp
    have lo : x*m≤B.card := eq ▸ Nat.le_mul_of_pos_right _ dp
    omega
  refine ⟨I∪J,?_,?_⟩
  · have count : J.card=I.card := card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hm h)
    rw [card_union_of_disjoint sep,count]; omega
  · intro c hc
    rcases mem_union.mp hc with old|new
    · obtain ⟨d,hd⟩ := menu c old
      exact ⟨_,(lift c d hd).1⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp new
      obtain ⟨d,hd⟩ := menu x hx
      exact ⟨_,(lift x d hd).2⟩

theorem lifted_size_count {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V'] [Fintype V'] [DecidableEq V']
    {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u) {I : Finset ℕ}
    (menu : Menu B u I) {B' : Finset V'} {u' : V'} (nu : u'≠0) (hs : B'+B'=univ.erase u')
    {m : ℕ} (big : B.card < m) (lift : ∀ c d, Split B u c d → Split B' u' c (d*m)) :
    I.card≤(rootSizes B').card := by
  obtain ⟨f,split⟩ := opposite_sizes menu
  have cnt := size_count nu hs (fun i : I => i.val) (fun i => f i.val*m)
    (fun i => lift _ _ (split i.val i.property)) (fun i j eq => by
      rcases eq with ⟨hi,_⟩|⟨cross,_⟩
      · exact Subtype.ext hi
      · have fi := fibre_bounds nz hole (split i.val i.property)
        have fj := fibre_bounds nz hole (split j.val j.property)
        have bot : m≤f j.val*m := Nat.le_mul_of_pos_left _ fj.2.1
        have top : i.val≤B.card := fi.2.2 ▸ Nat.le_mul_of_pos_right _ fi.2.1
        omega)
  simpa only [Fintype.card_coe] using cnt

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.Menu
#print axioms Green51MultiplicativeRootSizes.fibre_bounds
#print axioms Green51MultiplicativeRootSizes.opposite_sizes
#print axioms Green51MultiplicativeRootSizes.doubled_menu
#print axioms Green51MultiplicativeRootSizes.lifted_size_count
