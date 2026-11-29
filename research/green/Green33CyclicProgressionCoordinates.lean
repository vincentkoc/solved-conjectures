import Green33ProgressionCharts

/-! The generator-coordinate definition agrees with near-filled cyclic
progressions in the original coordinates. -/
open Finset
namespace Green33IntervalMenus
open Green33GeometricCells Green33IntervalBlocks
variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]

def nearProgression (X Y : Finset (ZMod N)) (d : ZMod N) (L : ℕ) : Prop :=
  2≤L ∧ L≤N ∧ ∃ a : ZMod N, 3000*(X.card*Y.card)≤3001*L ∧
    2999*L≤3000*(rect X Y ∩ cell a d L).card

omit [NeZero N] in
private theorem chart_cell (e : ZMod N ≃+ ZMod N) (a d : ZMod N) (L : ℕ) :
    (cell a d L).map e.toEquiv.toEmbedding = cell (e a) (e d) L := by
  unfold cell
  rw [map_eq_image,image_image]
  congr 1
  funext i
  change e (a+i•d)=e a+i•e d
  rw [map_add,map_nsmul]

omit [NeZero N] in
private theorem chart_rect (e : ZMod N ≃+ ZMod N) (X Y : Finset (ZMod N)) :
    (rect X Y).map e.toEquiv.toEmbedding=rect (chartSet X e) (chartSet Y e) := by
  ext z
  constructor
  · rintro h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_image.mp hv
    obtain ⟨xmem,ymem⟩ := mem_product.mp mem
    exact mem_image.mpr ⟨(e x,e y),mem_product.mpr
      ⟨mem_map.mpr ⟨x,xmem,rfl⟩,mem_map.mpr ⟨y,ymem,rfl⟩⟩,(e.map_add x y).symm⟩
  · rintro h
    obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_image.mp h
    obtain ⟨xmem,ymem⟩ := mem_product.mp mem
    obtain ⟨u,hu,rfl⟩ := mem_map.mp xmem
    obtain ⟨v,hv,rfl⟩ := mem_map.mp ymem
    exact mem_map.mpr ⟨u+v,mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩,e.map_add ..⟩

omit [NeZero N] in
theorem direction_in_coordinates (e : ZMod N ≃+ ZMod N) {d : ZMod N} (step : e d=1)
    (X Y : Finset (ZMod N)) (L : ℕ) :
    nearProgression X Y d L ↔ nearCell (chartSet X e) (chartSet Y e) L := by
  have count (a : ZMod N) : (rect (chartSet X e) (chartSet Y e) ∩ cell (e a) 1 L).card =
      (rect X Y ∩ cell a d L).card := by
    rw [←step,←chart_cell,←chart_rect,←map_inter,card_map]
  constructor
  · rintro ⟨hl,hr,a,cap,hits⟩
    exact ⟨hl,hr,e a,by simpa [chartSet] using cap,by rwa [count]⟩
  · rintro ⟨hl,hr,b,cap,hits⟩
    refine ⟨hl,hr,e.symm b,by simpa [chartSet] using cap,?_⟩
    simpa only [←count,AddEquiv.apply_symm_apply] using hits

omit [NeZero N] in
theorem chart_arm (e : ZMod N ≃+ ZMod N) (A : Finset (ZMod N)) (f : ZMod N → ι) (i : ι) :
    chartSet (arm A f i) e=arm (chartSet A e) (fun z => f (e.symm z)) i := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    obtain ⟨ha,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_map.mpr ⟨x,ha,rfl⟩,by simpa using eq⟩
  · intro h
    obtain ⟨hx,eq⟩ := mem_filter.mp h
    obtain ⟨x,xa,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨x,mem_filter.mpr ⟨xa,by simpa using eq⟩,rfl⟩

noncomputable def progressionOutputs (A : Finset (ZMod N)) (f : ZMod N → ι) (d : ZMod N) :=
  outputs A f (fun i j => ∃ L,nearProgression (arm A f i) (arm A f j) d L)

theorem covered_in_chart (A : Finset (ZMod N)) (f : ZMod N → ι) (e : ZMod N ≃+ ZMod N)
    {d : ZMod N} (step : e d=1) :
    progressionOutputs A f d ⊆ chartOutputs A e (fun z => f (e.symm z)) := by
  intro v hv
  obtain ⟨i,j,⟨L,near⟩,inside⟩ := (mem_outputs ..).mp hv
  have eligible := (direction_in_coordinates e step _ _ _).mp near
  have mem : e v∈(rect (arm A f i) (arm A f j)).map e.toEquiv.toEmbedding :=
    mem_map.mpr ⟨v,inside,rfl⟩
  rw [chart_rect,chart_arm,chart_arm] at mem
  rw [chart_arm,chart_arm] at eligible
  exact mem_map.mpr ⟨e v,(mem_outputs ..).mpr ⟨i,j,⟨L,eligible⟩,mem⟩,e.symm_apply_apply v⟩

#print axioms direction_in_coordinates
#print axioms chart_arm
#print axioms covered_in_chart
end Green33IntervalMenus
