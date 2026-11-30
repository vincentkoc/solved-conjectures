import Erdos722PolynomialOrbitPackings
import Erdos722WilsonPairSpectrum
import Erdos722ProjectiveSublines

/-! Complete common-action packings on every sufficiently large admissible
pair order and on the orders supplied by the classical Witt subline systems. -/
namespace Erdos722.ResilientOrbits
open Finset Equiv Filter Topology RegularPacking
open scoped Classical
noncomputable section

def FullOrbits {v : ℕ} (D : Finset (Finset (Fin v))) (r k N : ℕ) : Prop :=
  ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
    ∃ e : Fin N → Fin v ≃ G,ListPacking (fun _ => D) e ∧
      (∀ i a,(regularCopy D (e i) a).IsBlockDesign r k) ∧
      (univ.image (fun p : Fin N × G => regularCopy D (e p.1) p.2)).card=N*v

theorem constant_list_orbits {r k : ℕ} (rank : 2≤r) (large : 2*r<k) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℕ in atTop,∃ N : ℕ,c*(v:ℝ)^(k-2*r+1)≤N*v ∧
      ∀ D : Finset (Finset (Fin v)),D.IsBlockDesign r k → FullOrbits D r k N := by
  obtain ⟨c,hc,works⟩ := canonical_polynomial_lists rank large
  refine ⟨c,hc,?_⟩
  filter_upwards [works,eventually_ge_atTop r] with v h vr
  obtain ⟨N,count,pack⟩ := h
  refine ⟨N,count,?_⟩
  intro D des G _ _ order
  obtain ⟨e,apart,full⟩ := pack G order (fun _ => D) (fun _ => des)
  obtain ⟨T,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin v))) (show r≤(univ : Finset (Fin v)).card by simpa using vr)
  obtain ⟨A,⟨hA,_⟩,_⟩ := des.2 T sz
  have inj : Function.Injective (fun p : Fin N × G => regularCopy D (e p.1) p.2) := by
    intro p q eq
    by_contra ne
    have ha : ((A.map (e p.1).toEmbedding).map (Equiv.mulRight p.2).toEmbedding)∈regularCopy D (e p.1) p.2 :=
      mem_regularCopy.mpr ⟨A,hA,rfl⟩
    change regularCopy D (e p.1) p.2=regularCopy D (e q.1) q.2 at eq
    exact disjoint_left.mp (apart p.1 q.1 p.2 q.2 ne) ha (by rw [←eq];exact ha)
  refine ⟨e,apart,full,?_⟩
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_fin,order]

theorem pair_orbit_spectrum (k : ℕ) (wide : 5≤k) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ v : ℕ in atTop,∃ N : ℕ,c*(v:ℝ)^(k-3)≤N*v ∧
      ((∀ i<2,(k-i).choose (2-i)∣(v-i).choose (2-i)) ↔
        ∃ D : Finset (Finset (Fin v)),D.IsBlockDesign 2 k ∧ FullOrbits D 2 k N) := by
  obtain ⟨c,hc,works⟩ := constant_list_orbits (r:=2) (k:=k) (by decide) (by omega)
  refine ⟨c,hc,?_⟩
  filter_upwards [works,PairDesign.pair_design_spectrum k (by omega)] with v law eq
  obtain ⟨N,count,pack⟩ := law
  refine ⟨N,by simpa only [show k-2*2+1=k-3 by omega] using count,?_,?_⟩
  · intro admissible
    obtain ⟨D,des⟩ := eq.mpr admissible
    exact ⟨D,des,pack D des⟩
  · exact fun ⟨D,des,_⟩ => eq.mp ⟨D,des⟩

theorem witt_orbit_sizes (p e : ℕ) [Fact p.Prime] (ep : 0<e) (width : 7≤p^e) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ d : ℕ in atTop,let v := (p^e)^d+1
      ∃ N : ℕ,c*(v:ℝ)^(p^e-4)≤N*v ∧ ∃ D : Finset (Finset (Fin v)),
        D.IsBlockDesign 3 (p^e+1) ∧ FullOrbits D 3 (p^e+1) N := by
  let q := p^e
  have big : 1<q := by dsimp [q];omega
  have grow : Tendsto (fun d : ℕ => q^d+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro V
    filter_upwards [eventually_ge_atTop V] with d hd
    have := Nat.lt_pow_self (n:=d) big
    omega
  obtain ⟨c,hc,works⟩ := constant_list_orbits (r:=3) (k:=q+1) (by decide) (by dsimp [q];omega)
  refine ⟨c,hc,?_⟩
  filter_upwards [grow.eventually works,eventually_gt_atTop 0] with d law dp
  obtain ⟨N,count,pack⟩ := law
  obtain ⟨D,des⟩ := Sublines.exists_prime_power_subline_design p e d ep dp
  refine ⟨N,?_,D,des,pack D des⟩
  simpa only [show q+1-2*3+1=p^e-4 by dsimp [q];omega] using count

theorem cubic_eight_subline_orbits :
    ∃ c : ℝ,0<c ∧ ∀ᶠ d : ℕ in atTop,let v : ℕ := 7^d+1
      ∃ N : ℕ,c*(v:ℝ)^3≤N*v ∧ ∃ D : Finset (Finset (Fin v)),D.IsBlockDesign 3 8 ∧ FullOrbits D 3 8 N := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa using witt_orbit_sizes 7 1 (by decide) (by decide)

#print axioms constant_list_orbits
#print axioms pair_orbit_spectrum
#print axioms witt_orbit_sizes
#print axioms cubic_eight_subline_orbits
end
end Erdos722.ResilientOrbits
