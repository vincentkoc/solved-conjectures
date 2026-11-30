import Erdos722SparseOrbitObstacles
import Erdos722DisjointRegularLists

/-! Polynomially many block-disjoint copies arranged in complete orbits of one
prescribed regular group. The designs in different orbits may be prescribed independently. -/
namespace Erdos722.ResilientOrbits
open Finset Filter Topology Equiv CyclicPacking RegularPacking HigherRegularPacking BlockRefinements
open scoped Classical
noncomputable section

def ListPacking {X G : Type*} [Group G] {N : ℕ} (D : Fin N → Finset (Finset X))
    (e : Fin N → X ≃ G) : Prop :=
  ∀ i j : Fin N,∀ a b : G,(i,a)≠(j,b) →
    Disjoint (regularCopy (D i) (e i) a) (regularCopy (D j) (e j) b)

theorem budget_for_list {G : Type*} [Group G] [Fintype G] {r k v N : ℕ} {c : ℝ}
    (order : Fintype.card G=v) (rk : r≤k) (hr : 1≤r)
    (room : (N*(v*v^r):ℕ)≤c*(v:ℝ)^(k-r+1))
    (avoid : ∀ D F : Finset (Finset G),(∀ A∈D,A.card=k) → (∀ B∈F,B.card=k) →
      (∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) → invariantUnderRight F →
      (F.card:ℝ)≤c*(v:ℝ)^(k-r+1) →
      ∃ σ : Perm G,(∀ A∈D,A.map σ.toEmbedding∉F) ∧
        ∀ g : G,g≠1 → ∀ A∈D,∀ B∈D,¬translateMatch A B (Equiv.mulRight g) σ)
    (D : Fin N → Finset (Finset G)) (u : ∀ i,∀ A∈D i,A.card=k)
    (thin : ∀ i,∀ A∈D i,∀ B∈D i,A≠B → (A∩B).card<r) :
    ∃ e : Fin N → Perm G,ListPacking D e := by
  let E (i : ℕ) : Finset (Finset G) := if hi : i<N then D ⟨i,hi⟩ else ∅
  have ei (i : ℕ) (hi : i<N) : E i=D ⟨i,hi⟩ := dif_pos hi
  have sizes (i : ℕ) (hi : i<N) : ∀ A∈E i,A.card=k := ei i hi ▸ u ⟨i,hi⟩
  have cap (i : ℕ) (hi : i<N) : (E i).card≤v^r := by
    rw [ei i hi,←order]
    exact (partial_degrees rk hr (u ⟨i,hi⟩) (thin ⟨i,hi⟩)).1
  obtain ⟨s,packed⟩ := pack_prefix E sizes cap (B:=N*(v*v^r)) (by rw [order])
    (fun i hi F f stable count => by
      rw [ei i hi]
      obtain ⟨σ,cross,clear⟩ := avoid _ F (u ⟨i,hi⟩) f (thin ⟨i,hi⟩) stable
        (le_trans (by exact_mod_cast count) room)
      exact ⟨σ,orbit_clears_obstacle _ F σ stable cross clear⟩)
  refine ⟨fun i => s i.val,?_⟩
  intro i j a b ne
  have h := packed i.val i.isLt j.val j.isLt a b (fun eq => ne (Prod.ext
    (Fin.ext (congrArg Prod.fst eq)) (congrArg (fun p : ℕ × G => p.2) eq)))
  simpa only [ei i.val i.isLt,ei j.val j.isLt] using h

theorem polynomial_partial_lists {r k : ℕ} (rank : 2≤r) (large : 2*r<k) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℕ in atTop,∃ N : ℕ,c*(v:ℝ)^(k-2*r+1)≤N*v ∧
      ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
        ∀ D : Fin N → Finset (Finset G),(∀ i,∀ A∈D i,A.card=k) →
          (∀ i,∀ A∈D i,∀ B∈D i,A≠B → (A∩B).card<r) → ∃ e : Fin N → Perm G,ListPacking D e := by
  obtain ⟨c,hc,h⟩ := eventually_resilient rank large
  obtain ⟨V,hV⟩ := exists_nat_ge (2/c)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop V,eventually_ge_atTop 1] with v law hv pos
  let n := k-2*r
  let N := ⌊c*(v:ℝ)^n⌋₊
  have vn : 1≤(v:ℝ) := by exact_mod_cast pos
  have npos : 1≤n := by dsimp [n];omega
  have grows : (v:ℝ)≤(v:ℝ)^n := by simpa using (pow_le_pow_right₀ vn npos)
  have threshold : 2≤c*(v:ℝ)^n := by
    have h₁ : 2/c≤(v:ℝ)^n := hV.trans ((by exact_mod_cast hv : (V:ℝ)≤v).trans grows)
    simpa [mul_comm] using (div_le_iff₀ hc).mp h₁
  have upper : (N:ℝ)≤c*(v:ℝ)^n := Nat.floor_le (by positivity)
  have lower : c*(v:ℝ)^n<(N:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨N,?_,?_⟩
  · have half : c/2*(v:ℝ)^n≤N := by linarith
    simpa only [pow_succ,←mul_assoc] using mul_le_mul_of_nonneg_right half (by positivity : 0≤(v:ℝ))
  · intro G _ _ order D u thin
    apply budget_for_list order (by omega : r≤k) (by omega : 1≤r) _ (law G order) D u thin
    push_cast
    calc
      _≤(c*(v:ℝ)^n)*((v:ℝ)*(v:ℝ)^r) := mul_le_mul_of_nonneg_right upper (by positivity)
      _=c*((v:ℝ)^n*(v:ℝ)^(r+1)) := by rw [pow_succ];ring
      _=_ := by rw [←pow_add,show n+(r+1)=k-r+1 by dsimp [n];omega]

theorem canonical_polynomial_lists {r k : ℕ} (rank : 2≤r) (large : 2*r<k) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℕ in atTop,∃ N : ℕ,c*(v:ℝ)^(k-2*r+1)≤N*v ∧
      ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
        ∀ D : Fin N → Finset (Finset (Fin v)),(∀ i,(D i).IsBlockDesign r k) →
          ∃ e : Fin N → Fin v ≃ G,ListPacking D e ∧
            ∀ i a,(regularCopy (D i) (e i) a).IsBlockDesign r k := by
  obtain ⟨c,hc,works⟩ := polynomial_partial_lists rank large
  refine ⟨c,hc,?_⟩
  filter_upwards [works] with v law
  obtain ⟨N,lower,pack⟩ := law
  refine ⟨N,lower,?_⟩
  intro G _ _ order D des
  let w : Fin v ≃ G := Fintype.equivOfCardEq (by rw [Fintype.card_fin,order])
  let E (i : Fin N) := transport w.toEmbedding (D i)
  have good (i : Fin N) : (E i).IsBlockDesign r k := transport_equiv_design (des i) w
  have thin (i : Fin N) (A) (ha : A∈E i) (B) (hb : B∈E i) (ne : A≠B) : (A∩B).card<r := by
    by_contra! big
    exact ne (unique_carrier (good i) big ha hb inter_subset_left inter_subset_right)
  obtain ⟨s,clear⟩ := pack G order E (fun i => (good i).1) thin
  let e (i : Fin N) := w.trans (s i)
  have copy (i : Fin N) (a : G) : regularCopy (D i) (e i) a=regularCopy (E i) (s i) a := by
    unfold regularCopy
    congr 1
    ext U
    constructor
    · intro h
      obtain ⟨A,ha,rfl⟩ := mem_transport.mp h
      exact mem_transport.mpr ⟨_,mem_transport.mpr ⟨A,ha,rfl⟩,Finset.map_map ..⟩
    · intro h
      obtain ⟨B,hb,rfl⟩ := mem_transport.mp h
      obtain ⟨A,ha,rfl⟩ := mem_transport.mp hb
      exact mem_transport.mpr ⟨A,ha,(Finset.map_map w.toEmbedding (s i).toEmbedding A).symm⟩
  exact ⟨e,fun i j a b ne => by rw [copy,copy];exact clear i j a b ne,
    fun i a => regular_copy_design (des i) (e i) a⟩

#print axioms budget_for_list
#print axioms polynomial_partial_lists
#print axioms canonical_polynomial_lists
end
end Erdos722.ResilientOrbits
