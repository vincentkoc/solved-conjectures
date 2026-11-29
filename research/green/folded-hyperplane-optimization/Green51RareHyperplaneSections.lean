import Green51FoldedSectionTransport
import Green51FoldedCircuitDetection
import Green51QuotientCircuitCoordinates

/-! # An exact section criterion for failure on every linear hyperplane -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51GirthFrame Green51PopularHyperplanes
open Green51CircuitQuantization Green53ParityThreshold Module
open scoped Classical
namespace Green51FoldedBalance

/-- A cube set at the specified size and a rare direction in every linear hyperplane. -/
def obstructed (n K M : ℕ) : Prop :=
  ∃ A : Finset (Cube n), K≤A.card ∧ ∀ H : Submodule F (Cube n), n≤finrank F H+1 →
    ∃ z∈H, (representatives A z).card≤M

theorem detects {n t h M : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n)
    {B : Finset (Cube h)} (c : ShortestOddCircuit B B) {A : Finset (Cube n)}
    (rare : ∀ b∈B,(representatives A (e (0,b))).card≤M) :
    ∀ H : Submodule F (Cube n), n≤finrank F H+1 → ∃ z∈H, (representatives A z).card≤M := by
  intro H high
  obtain ⟨b,hb,mem⟩ := hits c (e.toLinearMap.comp (LinearMap.inr F (Cube t) (Cube h))) H high
  exact ⟨e (0,b),mem,rare b hb⟩

theorem exact_sections (n K M : ℕ) : obstructed n K M ↔
    ∃ h t : ℕ, t+h=n ∧ ∃ e : (Cube t × Cube h) ≃ₗ[F] Cube n, ∃ B : Finset (Cube h),
      ShortestOddCircuit B B ∧ Submodule.span F (B : Set (Cube h))=⊤ ∧
      ∃ A : Cube t → Finset (Cube h), K≤∑ y,(A y).card ∧
        ∀ b∈B,(∑ y,(representatives (A y) b).card)≤M := by
  constructor
  · rintro ⟨A,large,bad⟩
    let D := univ.filter (fun v : Cube n => (representatives A v).card≤M)
    rcases choose_circuit D with ⟨f,ok⟩|⟨C,c⟩
    · have dim : n≤finrank F f.ker+1 := by
        have sum := f.finrank_range_add_finrank_ker
        have cap := Submodule.finrank_le f.range
        rw [finrank_self] at cap
        rw [finrank_fin_fun] at sum
        omega
      obtain ⟨z,hz,rare⟩ := bad f.ker dim
      exact (zero_ne_one ((LinearMap.mem_ker.mp hz).symm.trans
        (ok z (mem_filter.mpr ⟨mem_univ _,rare⟩)))).elim
    · obtain ⟨h,t,_,dims,e,B,cb,full,image⟩ := Green51CircuitQuantization.coordinates c
      refine ⟨h,t,dims,e,B,cb,full,sectionAt e A,?_,?_⟩
      · rwa [Green51SharpLoss.section_mass]
      · intro b hb
        rw [Green51SharpLoss.section_pairs]
        have mem : e (0,b)∈C := image ▸ mem_map.mpr ⟨b,hb,rfl⟩
        exact (mem_filter.mp (c.1 mem)).2
  · rintro ⟨h,t,_,e,B,c,_,A,large,rare⟩
    refine ⟨assemble e A,by rwa [assemble_volume],detects e c ?_⟩
    simpa only [assemble_direction] using rare

end Green51FoldedBalance

#print axioms Green51FoldedBalance.obstructed
#print axioms Green51FoldedBalance.detects
#print axioms Green51FoldedBalance.exact_sections
