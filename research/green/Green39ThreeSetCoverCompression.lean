import Green39ThreeListSelections
import Green39UniformTestFibres

/-! # A finite three-list description of a cover with small three-set growth -/

open Finset Green39ThreeListSelections Green39UniformTestFibres
open scoped Classical Pointwise

namespace Green39ThreeSetCoverCompression

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

omit [Fintype G] in
private theorem bound_fibre (A T S : Finset G) {K n M : ℕ} (sparse : ¬crowded K n M A)
    (ne : T.Nonempty) (len : T.card≤n) (growth : (T+S).card≤K*T.card)
    (c : G) (B : Finset S) (inside : ∀ x∈B,c-x.val∈A) : B.card≤M := by
  have small : (A∩({c}-S)).card < M := by
    by_contra! h
    exact sparse ⟨T,S,c,ne,len,growth,h⟩
  apply (le_trans _ small.le)
  apply card_le_card_of_injOn (fun x : S => c-x.val)
  · intro x hx
    exact mem_inter.mpr ⟨inside x hx,mem_sub.mpr ⟨c,mem_singleton_self _,x.val,x.property,rfl⟩⟩
  · intro x _ y _ eq
    exact Subtype.ext (sub_right_inj.mp eq)

theorem compress (A T X Y : Finset G) (cov : A+T=univ) (ne : T.Nonempty)
    (nx : X.Nonempty) (ny : Y.Nonempty) {n K s H M r v : ℕ}
    (sparse : ¬crowded K n M A) (len : T.card≤n)
    (gx : (T+X).card≤K*T.card) (gy : (T+Y).card≤K*T.card)
    (xs : s ≤ X.card) (ys : s ≤ Y.card) (ht : H ≤ s)
    (leftCost : ((Fintype.card G*T.card*Y.card:ℕ):ℝ)*M.choose H*((s:ℝ)/X.card)^H<1)
    (rightCost : ((Fintype.card G*T.card:ℕ):ℝ)*(s*M).choose H*((s:ℝ)/Y.card)^H<1)
    (rich : r*(H*H)<s*s)
    (lastCost : Fintype.card G*(T.card-r)^v<T.card^v) :
    ∃ (U V W : Finset G),U⊆X ∧ V⊆Y ∧ W⊆T ∧ U.card=s ∧ V.card=s ∧ W.card≤v ∧
      A+(W+U+V)=univ := by
  classical
  let _ : Nonempty X := nx.to_subtype
  let _ : Nonempty Y := ny.to_subtype
  have pick (i : G) (x : X) (y : Y) : ∃ z : T, i-x.val-y.val-z.val∈A := by
    obtain ⟨a,ha,z,hz,eq⟩ := mem_add.mp (show i-x.val-y.val∈A+T by rw [cov];exact mem_univ _)
    exact ⟨⟨z,hz⟩,by rw [←eq,add_sub_cancel_right];exact ha⟩
  choose f good using pick
  have row (i : G) (_ : i∈(univ : Finset G)) (x : X) (z : T) :
      ((univ : Finset Y).filter fun y => f i x y=z).card≤M := by
    apply bound_fibre A T Y sparse ne len gy (i-x.val-z.val)
    intro y hy
    have h := good i x y
    rw [(mem_filter.mp hy).2] at h
    convert h using 1
    abel
  have col (i : G) (_ : i∈(univ : Finset G)) (z : T) (y : Y) :
      ((univ : Finset X).filter fun x => f i x y=z).card≤M := by
    apply bound_fibre A T X sparse ne len gx (i-y.val-z.val)
    intro x hx
    have h := good i x y
    rw [(mem_filter.mp hx).2] at h
    convert h using 1
    abel
  obtain ⟨U,V,W,us,vs,ws,all⟩ := select univ f (by simpa using xs) (by simpa using ys) ht row col
    (by simpa using leftCost) (by simpa using rightCost) rich (by simpa using lastCost)
  let u := U.map (Function.Embedding.subtype (·∈X))
  let v' := V.map (Function.Embedding.subtype (·∈Y))
  let w := W.map (Function.Embedding.subtype (·∈T))
  refine ⟨u,v',w,(fun _ hx => U.property_of_mem_map_subtype hx),(fun _ hx => V.property_of_mem_map_subtype hx),
    (fun _ hx => W.property_of_mem_map_subtype hx),by simpa [u] using us,by simpa [v'] using vs,
    by simpa [w] using ws,eq_univ_of_forall fun i => ?_⟩
  obtain ⟨x,hx,y,hy,hz⟩ := all i (mem_univ i)
  let z := f i x y
  exact mem_add.mpr ⟨i-x.val-y.val-z.val,good i x y,z.val+x.val+y.val,
    mem_add.mpr ⟨z.val+x.val,mem_add.mpr ⟨z.val,mem_map_of_mem _ hz,x.val,mem_map_of_mem _ hx,rfl⟩,
      y.val,mem_map_of_mem _ hy,rfl⟩,by abel⟩

#print axioms compress

end Green39ThreeSetCoverCompression
