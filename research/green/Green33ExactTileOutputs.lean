import Green33ExactTileLift
import Green33IntervalRoundedCells
import Green33TranslateOverlap

/-! Count the union from arbitrary overlapping subrectangles of a single set. -/
namespace Green33ExactInterval
open Finset Green33IntervalBlocks Green33IntervalBoundary Green33TranslateOverlap
open scoped Pointwise
variable {N : ℕ} [NeZero N]

/-- Endpoints of all unit steps within a set of labels. -/
def endpoints (S : Finset (ZMod N)) : Finset (ZMod N) :=
  starts S 1 ∪ (starts S 1).image (·+1)

private theorem lift_adjacent (S X : Finset (ZMod N)) (inc : X⊆S) (a : ZMod N)
    (near : ∀ i∈coordinates X a,adjacent (coordinates X a) i) : X⊆endpoints S := by
  intro x hx
  let n := (x-a).val
  have eq : a+(n:ZMod N)=x := by simp [n]
  have coord : n∈coordinates X a := ⟨ZMod.val_lt _,eq ▸ hx⟩
  rcases near n coord with higher|⟨j,hj,low⟩
  · apply mem_union_left
    refine mem_filter.mpr ⟨inc hx,inc ?_⟩
    have val := higher.2
    simpa [Nat.cast_add,←add_assoc,eq] using val
  · apply mem_union_right
    let y := a+(j:ZMod N)
    have step : y+1=x := by
      rw [←eq,←low,Nat.cast_add,Nat.cast_one];dsimp only [y];abel
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨inc hj.2,step ▸ inc hx⟩,step⟩

omit [NeZero N] in
/-- Addition with unique ordered inputs implies the two factors share at most
one label, even when their subsets of S were selected independently. -/
theorem length_budget (S X Y : Finset (ZMod N)) (hx : X⊆S) (hy : Y⊆S)
    (inj : Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2) ((X ×ˢ Y : Finset _):Set _))
    (z : ZMod N) {L : ℕ} (ln : L≤N) (eq : rect X Y=cell z 1 L) : 4*L≤(S.card+1)^2 := by
  have cap : (X∩Y).card≤1 := card_le_one.mpr fun x ax y ay => by
    obtain ⟨xx,xy⟩ := mem_inter.mp ax
    obtain ⟨yx,yy⟩ := mem_inter.mp ay
    exact congrArg Prod.fst (@inj (x,y) (mem_product.mpr ⟨xx,yy⟩) (y,x) (mem_product.mpr ⟨yx,xy⟩) (add_comm ..))
  have union := card_le_card (union_subset hx hy)
  have count := card_union_add_card_inter X Y
  have len : L=X.card*Y.card := by
    rw [←cyclic_cell_card ln z,←eq]
    exact (card_image_of_injOn inj).trans (card_product X Y)
  have sz : X.card+Y.card≤S.card+1 := by omega
  rw [len,←Nat.mul_assoc]
  exact (four_mul_le_sq_add _ _).trans (Nat.pow_le_pow_left sz 2)

/-- Outputs from any directly represented arithmetic progression having the
given step. Origins, lengths and the two summand subsets may all vary. -/
noncomputable def stepOutputs (S : Finset (ZMod N)) (d : ZMod N) : Finset (ZMod N) := by
  classical
  exact univ.filter fun x => ∃ X⊆S,∃ Y⊆S,x∈rect X Y ∧
    Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2) ((X ×ˢ Y : Finset _):Set _) ∧
    ∃ z L,2≤L ∧ L≤N ∧ rect X Y=cell z d L

/-- All outputs of all exact nontrivial direct interval rectangles drawn from
S. The two subsets may overlap and may be chosen afresh for every output. -/
noncomputable def intervalOutputs (S : Finset (ZMod N)) : Finset (ZMod N) := stepOutputs S 1

/-- Each covered residue has a representation using an endpoint of a unit
step already present in the ambient label set. -/
theorem subset_endpoints (S : Finset (ZMod N)) (sparse : 3*(S.card+1)^2≤8*N+4) :
    intervalOutputs S ⊆ endpoints S + S := by
  classical
  intro t ht
  obtain ⟨X,hx,Y,hy,hit,inj,z,L,two,ln,im⟩ := (mem_filter.mp ht).2
  have bound := length_budget S X Y hx hy inj z ln im
  have short : 3*L≤2*N+1 := by omega
  have start : z∈rect X Y := by rw [im]; apply (cell_digit ln z z).mpr;simp;omega
  obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp start
  change a+b=z at eq
  rw [←eq] at im
  have tile := coordinate_tiles X Y (mem_product.mp hab).1 (mem_product.mp hab).2 short im inj
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hit
  rcases one_adjacent_factor tile two with left|right
  · exact add_mem_add (lift_adjacent S X hx a left (mem_product.mp huv).1) (hy (mem_product.mp huv).2)
  · change u+v∈endpoints S+S
    rw [add_comm u v]
    exact add_mem_add (lift_adjacent S Y hy b right (mem_product.mp huv).2) (hx (mem_product.mp huv).1)

/-- Finite estimate in terms of the labels whose unit translates stay in S. -/
theorem interval_output_bound (S : Finset (ZMod N)) (sparse : 3*(S.card+1)^2≤8*N+4) :
    (intervalOutputs S).card≤2*(starts S 1).card*S.card := by
  have marks : (endpoints S).card≤2*(starts S 1).card := by
    exact (card_union_le _ _).trans (by
      have m : ((starts S 1).image (·+1)).card≤(starts S 1).card := card_image_le
      omega)
  exact (card_le_card (subset_endpoints S sparse)).trans ((card_add_le ..).trans (Nat.mul_le_mul_right _ marks))

#print axioms endpoints
#print axioms length_budget
#print axioms stepOutputs
#print axioms intervalOutputs
#print axioms subset_endpoints
#print axioms interval_output_bound
end Green33ExactInterval
