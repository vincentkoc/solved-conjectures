import Green53ColourTestEquivalences

/-! # Balanced quadratic colourings requiring exactly one witness per output coordinate -/

open scoped Pointwise

open Green53QuadraticProfiles Green53CommonShiftSpace
open scoped Classical
namespace Green53ColourProducts

local notation "F" => ZMod 2

noncomputable def one_class : ClassModel (Binary 1) (Binary 1) (Fin 1) where
  value := id
  polar := 0
  quadratic := by intro a x; simp [← add_assoc,ZModModule.add_self]
  balanced := by
    intro y
    let e : {x : Binary 1 // id x=y} ≃ Unit :=
      { toFun := fun _ => .unit, invFun := fun _ => ⟨y,rfl⟩,
        left_inv := fun x => Subtype.ext x.property.symm, right_inv := fun _ => rfl }
    simp [Nat.card_congr e]
  trivial := by
    intro h all
    obtain ⟨b,hb,hz⟩ := all 0
    simpa [show b=0 from hb] using hz
  zero_fibre := ⟨⊥,fun _ => Iff.rfl⟩
  label := fun _ => 0
  pairs i := by
    obtain rfl : i=0 := Subsingleton.elim _ _
    exact ⟨0,fun _ => 1,fun h => zero_ne_one (congrFun h 0),rfl,rfl⟩
  rare := by decide
  complete := by
    intro Y
    change selected_doubles id Y={0} ↔ _
    constructor
    · intro eq' i
      by_contra! none
      have empty : Y=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx =>
        none x hx (Subsingleton.elim _ _))
      have hit : (fun _ : Fin 1 => (1:F))∈selected_doubles id Y := by simp [selected_doubles,empty]
      rw [eq',Set.mem_singleton_iff] at hit
      exact one_ne_zero (congrFun hit 0)
    · intro covered
      obtain ⟨y,hy,_⟩ := covered 0
      apply Set.Subset.antisymm _ ((Set.singleton_subset_iff).mpr (zero_difference id Function.surjective_id Y))
      intro h hit
      obtain ⟨x,hx,hz⟩ := (cell_double_iff _ _ _).mp (hit y hy)
      exact add_left_cancel (a:=x) (b:=h) (c:=0) (by simpa [show x=y from hx] using hz)

theorem class_models (d : ℕ) (pos : 0<d) : ∃ k, 2*k=d*(d+1) ∧
    Nonempty (ClassModel (Binary k) (Binary d) (Fin d)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  clear pos
  induction d with
  | zero => exact ⟨1,rfl,⟨one_class⟩⟩
  | succ d ih =>
    obtain ⟨k,dim,⟨E⟩⟩ := ih
    let V := Binary (d+1)
    let U := F × (V × Binary k)
    let m := 1+(d+1)+k
    let e : U ≃ₗ[F] Binary m := (Module.finBasisOfFinrankEq F U (n:=m) (by
      simp [U,V,Binary,m,Module.finrank_prod,Nat.add_assoc])).equivFun
    let j : (F × V) ≃ₗ[F] Binary (d+2) := (Module.finBasisOfFinrankEq F _ (n:=d+2) (by
      simp [V,Binary,Module.finrank_prod];omega)).equivFun
    let i : Option (Fin (d+1)) ≃ Fin (d+2) := Fintype.equivFinOfCardEq (by simp)
    refine ⟨m,?_,⟨reindex_classes (extend_classes E) e j i⟩⟩
    dsimp only [m];nlinarith

end Green53ColourProducts

#print axioms Green53ColourProducts.one_class
#print axioms Green53ColourProducts.class_models
