import Green33IntervalTuranDensity

/-! Changing generator conjugates the interval problem. Different coordinates
may carry different partitions of the same input set. -/
open Finset
open scoped Classical
namespace Green33IntervalMenus
open Green33GeometricCells Green33IntervalBlocks
variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]

def chartSet (A : Finset (ZMod N)) (e : ZMod N ≃+ ZMod N) : Finset (ZMod N) :=
  A.map e.toEquiv.toEmbedding

def chartVertex (A : Finset (ZMod N)) (e : ZMod N ≃+ ZMod N) (x : A) : chartSet A e :=
  ⟨e x,mem_map.mpr ⟨x.val,x.property,rfl⟩⟩

omit [NeZero N] in
theorem chart_injective (A : Finset (ZMod N)) (e : ZMod N ≃+ ZMod N) :
    Function.Injective (chartVertex A e) :=
  fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))

def chartGraph (A : Finset (ZMod N)) (e : ZMod N ≃+ ZMod N) (f : ZMod N → ι) : SimpleGraph A :=
  (intervalGraph (chartSet A e) f).comap (chartVertex A e)

noncomputable def chartOutputs (A : Finset (ZMod N)) (e : ZMod N ≃+ ZMod N) (f : ZMod N → ι) :
    Finset (ZMod N) :=
  (outputs (chartSet A e) f (anyInterval (chartSet A e) f)).map e.symm.toEquiv.toEmbedding

theorem chart_clique_bound (A : Finset (ZMod N)) (e : ZMod N ≃+ ZMod N) (f : ZMod N → ι)
    (crit : A.card^2≤3*N) (U : Finset A) (cl : (chartGraph A e f).IsClique (U:Set A)) :
    U.card≤6257 := by
  classical
  let g := chartVertex A e
  let V := U.image g
  have bound := interval_clique_bound (chartSet A e) f (by simpa [chartSet] using crit) V (by
    rintro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact cl hu hv (fun eq => ne (congrArg g eq)))
  change (U.image g).card≤6257 at bound
  rwa [card_image_of_injective _ (chart_injective A e)] at bound

theorem represent_chart_output (A : Finset (ZMod N)) (e : ZMod N ≃+ ZMod N) (f : ZMod N → ι)
    {v : ZMod N} (hv : v∈chartOutputs A e f) :
    ∃ x y : A, (chartGraph A e f).Adj x y ∧ x.val+y.val=v := by
  classical
  obtain ⟨z,hm,hz⟩ := mem_map.mp hv
  obtain ⟨i,j,edge,inside⟩ := (mem_outputs ..).mp hm
  obtain ⟨⟨a,b⟩,mem,eq⟩ := mem_image.mp inside
  obtain ⟨ha,hb⟩ := mem_product.mp mem
  obtain ⟨haa,ai⟩ := mem_filter.mp ha
  obtain ⟨hbb,bj⟩ := mem_filter.mp hb
  obtain ⟨x,hx,rfl⟩ := mem_map.mp haa
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hbb
  refine ⟨⟨x,hx⟩,⟨y,hy⟩,?_,?_⟩
  · change anyInterval (chartSet A e) f (f (e x)) (f (e y))
    change f (e x)=i at ai
    change f (e y)=j at bj
    rwa [ai,bj]
  · change e x+e y=z at eq
    change e.symm z=v at hz
    rw [← e.map_add] at eq
    simp only [←hz,←eq,AddEquiv.symm_apply_apply]

#print axioms chart_clique_bound
#print axioms represent_chart_output
end Green33IntervalMenus
