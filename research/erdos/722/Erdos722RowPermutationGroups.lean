import Erdos722ThreeColourSlopePairing

/-! # Subgroups of point permutations cut out by arbitrary binary slope rows -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem rowForm_add (v w : Datum d) : rowForm (v+w)=rowForm v+rowForm w := by
  have eq (c : Fibre) (x : Cube d) : slope c (v+w) x=slope c v x+slope c w x :=
    LinearMap.congr_fun ((slopeRestriction c (⊤ : Submodule (ZMod 2) (Cube d))).map_add v w) (⟨x,trivial⟩ : (⊤ : Submodule (ZMod 2) (Cube d)))
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change slope (1,0) (v+w) x+slope (0,1) (v+w) y=(_+_)+(_+_)
  rw [eq,eq]
  change _=(slope (1,0) v x+slope (0,1) v y)+(slope (1,0) w x+slope (0,1) w y)
  abel

def readRows (W : RowSpace d) : Datum d →+ Module.Dual (ZMod 2) W :=
  AddMonoidHom.mk' (fun v => (rowForm v).comp W.subtype) fun v w => by rw [rowForm_add];rfl

theorem readRows_onto (W : RowSpace d) : Function.Surjective (readRows W) := by
  intro f
  obtain ⟨h,hh⟩ := f.exists_extend
  obtain ⟨v,rfl⟩ := rowForm_onto h
  exact ⟨v,hh⟩

theorem readRows_kernel (W : RowSpace d) (v : Datum d) :
    v∈(readRows W).ker ↔ Annihilates v W :=
  ⟨fun h x hx => LinearMap.congr_fun (show (rowForm v).comp W.subtype=0 from h) (⟨x,hx⟩ : W),
    fun h => LinearMap.ext fun x => h x.prop⟩

theorem row_index (W : RowSpace d) : (readRows W).ker.index=2^Module.finrank (ZMod 2) W := by
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (readRows_onto W),
    Nat.card_congr (AddSubgroup.topEquiv (G:=Module.Dual (ZMod 2) W)).toEquiv,
    Module.natCard_eq_pow_finrank (K:=ZMod 2),Subspace.dual_finrank_eq]
  simp

def rowGroup (g : Gauge d) (W : RowSpace d) : Subgroup (Perm (Fin (4*2^d))) where
  carrier := {p | ∃ v,v∈(readRows W).ker ∧ pointMap g v=p}
  one_mem' := ⟨0,(readRows W).ker.zero_mem,pointMap_zero g⟩
  mul_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨_,(readRows W).ker.add_mem hv hw,pointMap_add ..⟩
  inv_mem' := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨_,(readRows W).ker.neg_mem hv,eq_inv_of_mul_eq_one_right ?_⟩
    rw [←pointMap_add,add_neg_cancel,pointMap_zero]

theorem mem_rowGroup (g : Gauge d) (W : RowSpace d) (v : Datum d) :
    pointMap g v∈rowGroup g W ↔ Annihilates v W :=
  ⟨fun ⟨w,h,e⟩ => (pointMap_injective g e) ▸ (readRows_kernel W w).mp h,
    fun h => ⟨v,(readRows_kernel W v).mpr h,rfl⟩⟩

theorem rowGroup_injective (g : Gauge d) : Function.Injective (rowGroup g) :=
  fun _ _ eq => annihilator_injective fun v => by rw [←mem_rowGroup g _ v,←mem_rowGroup g _ v,eq]

theorem constants_zero (w : Fibre) : rowForm (d:=d) (fun _ => w)=0 := by
  have scalar (c : Fibre) (x : Cube d) : slope c (fun _ => w) x=0 :=
    (flat_iff c _ (⊤ : Submodule (ZMod 2) (Cube d))).mp (flat_const c _ w) (show x∈(⊤ : Submodule (ZMod 2) (Cube d)) from trivial)
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change slope (1,0) _ x+slope (0,1) _ y=0
  simp only [scalar,add_zero]

theorem rank_edit_bound (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (W : RowSpace d) (h : ∀ v,v∈survivors hd g b ↔ Annihilates v W) :
    Module.finrank (ZMod 2) W≤2*(changed (cosets g u) b).card := by
  have ker : survivors hd g b=(readRows W).ker := by ext v;rw [h,readRows_kernel]
  have bound := survivor_index hd g u b (fun w => (h _).mpr (by simp [Annihilates,constants_zero]))
  rw [ker,row_index,show 4=2^2 by decide,←pow_mul] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound

#print axioms row_index
#print axioms rowGroup_injective
#print axioms rank_edit_bound
end
end Erdos722.ThreeColourRows
