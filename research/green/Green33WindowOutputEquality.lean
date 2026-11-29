import Green33WindowCyclicLift
import Green33ExactTileDirections

/-! Characterize all directly represented cyclic intervals with one window of holes. -/
namespace Green33WindowTiles
open Finset Green33IntervalBlocks Green33IntervalBoundary Green33ExactInterval Green33TranslateOverlap
open scoped Pointwise
variable {N : ℕ} [NeZero N]

/-- All endpoints in S of positive cyclic differences at most W+1. -/
def nearEnds (S : Finset (ZMod N)) (W : ℕ) : Finset (ZMod N) :=
  (Icc 1 (min (W+1) (N-1))).biUnion fun j => stepEndpoints S (j:ZMod N)

/-- All sums certified by independently selected subrectangles with one
window of missing sites. Every output outside the window is required. -/
noncomputable def windowOutputs (S : Finset (ZMod N)) (W : ℕ) : Finset (ZMod N) := by
  classical
  exact univ.filter fun t => ∃ X⊆S, ∃ Y⊆S,t∈rect X Y ∧
    ∃ z L p w,w≤W ∧ Certificate X Y z L p w

private theorem near_lifts (S X : Finset (ZMod N)) (sub : X⊆S) (a : ZMod N) {w W : ℕ} (width : w≤W)
    (haveNbr : ∀ i∈coordinates X a,near (coordinates X a) (w+1) i) : X⊆nearEnds S W := by
  intro x hx
  let n := (x-a).val
  have eq : a+(n:ZMod N)=x := by simp [n]
  have c : n∈coordinates X a := ⟨ZMod.val_lt _,eq ▸ hx⟩
  obtain ⟨j,pos,small,hi|⟨u,hu,ue⟩⟩ := haveNbr n c
  · have jn := hi.1
    refine mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨by omega,le_min (by omega) (by omega)⟩,?_⟩
    apply mem_union_left
    refine mem_filter.mpr ⟨sub hx,sub ?_⟩
    have val := hi.2
    simpa [Nat.cast_add,←add_assoc,eq] using val
  · have nl := c.1
    refine mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨by omega,le_min (by omega) (by omega)⟩,?_⟩
    apply mem_union_right
    let z := a+(u:ZMod N)
    have step : z+(j:ZMod N)=x := by rw [←eq,←ue,Nat.cast_add];dsimp only [z];abel
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨sub hu.2,step ▸ sub hx⟩,step⟩

theorem outputs_use_neighbours (S : Finset (ZMod N)) (W : ℕ) (sparse : 3*(S.card+1)^2+16*W≤8*N+4) :
    windowOutputs S W ⊆ nearEnds S W+S := by
  classical
  intro x hx
  obtain ⟨X,xs,Y,ys,hit,z,L,p,w,width,cert⟩ := (mem_filter.mp hx).2
  have start := cert.2.2.2.2.2.1
  obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp start
  change a+b=z at eq
  rw [←eq] at cert
  have short := certificate_short S X Y xs ys _ cert width sparse
  obtain ⟨U,V,len,tile⟩ := lift_window X Y (mem_product.mp hab).1 (mem_product.mp hab).2 cert short
  have two := cert.1
  have fit := cert.2.2.1
  have orient := window_neighbours tile (by omega) (by omega)
  obtain ⟨⟨u,v⟩,hin,rfl⟩ := mem_image.mp hit
  rcases orient with allX|allY
  · exact add_mem_add (near_lifts S X xs a width allX (mem_product.mp hin).1) (ys (mem_product.mp hin).2)
  · change u+v∈nearEnds S W+S
    rw [add_comm u v]
    exact add_mem_add (near_lifts S Y ys b width allY (mem_product.mp hin).2) (xs (mem_product.mp hin).1)

omit [NeZero N] in
private theorem two_sites (a b : ZMod N) (j : ℕ) (pos : 0<j) (small : j<N) :
    Certificate {a,a+j} {b} (a+b) (j+1) 1 (j-1) := by
  let X : Finset (ZMod N) := {a,a+j}
  let Y : Finset (ZMod N) := {b}
  have left : a+b∈rect X Y := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_insert_self ..,mem_singleton_self _⟩,rfl⟩
  have second : (a+j)+b∈rect X Y := mem_image.mpr ⟨(a+j,b),mem_product.mpr
    ⟨mem_insert_of_mem (mem_singleton_self _),mem_singleton_self _⟩,rfl⟩
  have right : a+b+(j:ZMod N)∈rect X Y := by convert second using 1; abel
  refine ⟨by omega,by omega,by omega,?_,?_,left,by simpa using right,?_⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ h' eq
    obtain rfl := mem_singleton.mp (mem_product.mp h).2
    obtain rfl := mem_singleton.mp (mem_product.mp h').2
    exact Prod.ext (add_right_cancel eq) rfl
  · intro t ht
    obtain ⟨⟨x,y⟩,hin,rfl⟩ := mem_image.mp ht
    obtain rfl := mem_singleton.mp (mem_product.mp hin).2
    rcases mem_insert.mp (mem_product.mp hin).1 with rfl|h
    · exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
    · obtain rfl := mem_singleton.mp h
      exact mem_image.mpr ⟨j,mem_range.mpr (by omega),by simp [nsmul_eq_mul];abel⟩
  · intro n nl good
    rcases (show n=0 ∨ n=j by omega) with rfl|rfl
    · simpa using left
    · exact right

/-- Any label with a short neighbour yields an admissible certificate with
only two attained sites, including when rare missing sites meet a boundary. -/
theorem neighbours_give_outputs (S : Finset (ZMod N)) (W : ℕ) :
    nearEnds S W+S ⊆ windowOutputs S W := by
  classical
  intro x hx
  obtain ⟨u,hu,b,hb,rfl⟩ := mem_add.mp hx
  obtain ⟨j,hj,endpoint⟩ := mem_biUnion.mp hu
  obtain ⟨pos,small⟩ := mem_Icc.mp hj
  have jw := small.trans (min_le_left ..)
  have jn := small.trans (min_le_right ..)
  have rep (a : ZMod N) (ha : a∈starts S (j:ZMod N)) (pick : u=a ∨ u=a+j) : u+b∈windowOutputs S W := by
    obtain ⟨base,next⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    refine ⟨mem_univ _,{a,a+j},insert_subset base (singleton_subset_iff.mpr next),{b},singleton_subset_iff.mpr hb,
      mem_image.mpr ⟨(u,b),mem_product.mpr ⟨by simpa using pick,mem_singleton_self _⟩,rfl⟩,
      a+b,j+1,1,j-1,by omega,two_sites a b j (by omega) (by omega)⟩
  rcases mem_union.mp endpoint with start|finish
  · exact rep u start (Or.inl rfl)
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp finish
    exact rep a ha (Or.inr rfl)

/-- All qualifying outputs are exactly the sums using a label with a
neighbour at a positive distance at most W+1. -/
theorem window_outputs_eq (S : Finset (ZMod N)) (W : ℕ) (sparse : 3*(S.card+1)^2+16*W≤8*N+4) :
    windowOutputs S W = nearEnds S W+S :=
  Subset.antisymm (outputs_use_neighbours S W sparse) (neighbours_give_outputs S W)

#print axioms nearEnds
#print axioms windowOutputs
#print axioms outputs_use_neighbours
#print axioms neighbours_give_outputs
#print axioms window_outputs_eq
end Green33WindowTiles
