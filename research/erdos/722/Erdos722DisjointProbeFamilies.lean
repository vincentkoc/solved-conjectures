import Erdos722DisjointColourContrasts

/-! # On disjoint subspaces each changed block can affect only one of the two scalar probe families -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open FourSymbolTranslations (symbolDirection)
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def probeMap (a : Fibre) : Module.Dual (ZMod 2) (Cube d) →+ Datum d where
  toFun f := probe f a
  map_zero' := by ext i <;> simp [probe]
  map_add' f g := by funext i;exact add_smul (f (mark i)) (g (mark i)) a

def restrictionMap (U : Submodule (ZMod 2) (Cube d)) : Module.Dual (ZMod 2) (Cube d) →+ Module.Dual (ZMod 2) U where
  toFun f := f.comp U.subtype
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restriction_index (U : Submodule (ZMod 2) (Cube d)) :
    (restrictionMap U).ker.index = 2^Module.finrank (ZMod 2) U := by
  have onto : Function.Surjective (restrictionMap U) := fun f => f.exists_extend
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr onto,
    Nat.card_congr (AddSubgroup.topEquiv (G:=Module.Dual (ZMod 2) U)).toEquiv,
    Module.natCard_eq_pow_finrank (K:=ZMod 2),Subspace.dual_finrank_eq]
  simp

theorem vanishing_iff (U : Submodule (ZMod 2) (Cube d)) (x : Cube d) :
    (∀ f∈(restrictionMap U).ker,f x=0) ↔ x∈U := by
  constructor
  · contrapose!
    intro out
    obtain ⟨f,nz,zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem out inferInstance
    refine ⟨f,?_,nz⟩
    apply LinearMap.ext
    intro y
    have hy : f y∈U.map f := Submodule.mem_map_of_mem y.prop
    rwa [zero,Submodule.mem_bot] at hy
  · intro mem f hf
    exact LinearMap.congr_fun (show f.comp U.subtype=0 from hf) (⟨x,mem⟩ : U)

def blind (B : Block d) (q : Quasigroup) (a : Fibre) := ∀ f,Period q (restriction B (probe f a))

theorem one_blind {U V : Submodule (ZMod 2) (Cube d)} (dis : Disjoint U V)
    (B : Block d) (q : Quasigroup) (diag : Diagonal q.val) (a b : Fibre)
    (passA : ∀ f∈(restrictionMap U).ker,Period q (restriction B (probe f a)))
    (passB : ∀ f∈(restrictionMap V).ker,Period q (restriction B (probe f b))) :
    blind B q a ∨ blind B q b := by
  classical
  let C := periods (q.val 0)
  have test (f : Module.Dual (ZMod 2) (Cube d)) (w : Fibre) :
      Period q (restriction B (probe f w)) ↔
      pairBits (symbolDirection w) (f (baseContrast B 0)) (f (baseContrast B 1))∈C := by
    rw [word_period_iff q diag,probe_difference]
  by_contra! neither
  obtain ⟨fa,failA⟩ := not_forall.mp neither.1
  obtain ⟨fb,failB⟩ := not_forall.mp neither.2
  obtain ⟨i,k⟩ := common_contrast C (square_periods (good_of_latin q diag)) (symbolDirection a) (symbolDirection b)
    ⟨_,_,fun h => failA ((test fa a).2 h)⟩ ⟨_,_,fun h => failB ((test fb b).2 h)⟩
  have hU := (vanishing_iff U (baseContrast B i)).mp (fun f hf =>
    (test_contrast f B i).symm.trans (k _ _ (.inl ((test f a).1 (passA f hf)))))
  have hV := (vanishing_iff V (baseContrast B i)).mp (fun f hf =>
    (test_contrast f B i).symm.trans (k _ _ (.inr ((test f b).1 (passB f hf)))))
  exact contrast_ne_zero B i ((Submodule.disjoint_def.mp dis) _ hU hV)

#print axioms one_blind
#print axioms restriction_index
end
end Erdos722.DiagonalPeriods
