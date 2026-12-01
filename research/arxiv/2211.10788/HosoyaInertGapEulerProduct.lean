import HosoyaInertGapBoxes

/-! The Euler product over primes congruent to three modulo four. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open Filter Finset Topology
open scoped Classical
noncomputable section

abbrev InertPrime := {q : Nat.Primes // q.val%4=3}
def bank (L : ℕ) : Finset Nat.Primes := (L.primesLE.subtype Nat.Prime).filter (fun q => q.val%4=3)
theorem bank_mem {L : ℕ} {q : Nat.Primes} : q∈bank L ↔ q.val≤L ∧ q.val%4=3 := by
  change ((⟨q.val,q.property⟩ : {x : ℕ // Nat.Prime x})∈(L.primesLE.subtype Nat.Prime).filter (fun x => x.val%4=3)) ↔ _
  rw [mem_filter,mem_subtype,Nat.mem_primesLE];simp [q.property]

def partialProduct (L : ℕ) : ℝ := ∏ q∈bank L,(1-gapMass q.val)
def survivalDensity : ℝ := ∏' q : InertPrime,(1-gapMass q.val.val)

theorem mass_bounds {q : ℕ} (qp : q.Prime) : 0≤gapMass q ∧ gapMass q≤1 := by
  have a : (2:ℝ)≤q := by exact_mod_cast qp.two_le
  have pow3 : (q:ℝ)≤(q:ℝ)^3 := by simpa using pow_le_pow_right₀ (a:= (q:ℝ)) (by linarith : (1:ℝ)≤q) (show 1≤3 by decide)
  have pow4 : (q:ℝ)^3+1≤(q:ℝ)^4 := by nlinarith [mul_nonneg (by linarith : (0:ℝ)≤q-2) (by positivity : (0:ℝ)≤(q:ℝ)^3)]
  have den : 0<((q:ℝ)^3-1)*((q:ℝ)^4-1) := mul_pos (by linarith) (by linarith)
  unfold gapMass
  exact ⟨div_nonneg (mul_nonneg (by linarith) (by positivity)) den.le,(div_le_one den).mpr
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))⟩

theorem gap_product : HasProd (fun q : InertPrime => 1-gapMass q.val.val) survivalDensity := by
  let f := fun s : Finset InertPrime => ∏ q∈s,(1-gapMass q.val.val)
  have bound (q : InertPrime) := mass_bounds q.val.property
  have anti : Antitone f := fun s t sub => prod_le_prod_of_subset_of_le_one sub
    (fun q _ => sub_nonneg.mpr (bound q).2) (fun q _ _ => sub_le_self _ (bound q).1)
  have bh : BddBelow (Set.range f) := ⟨0,fun _ ⟨s,h⟩ => h ▸ prod_nonneg (fun q _ => sub_nonneg.mpr (bound q).2)⟩
  have lim : HasProd (fun q : InertPrime => 1-gapMass q.val.val) (⨅ s,f s) := tendsto_atTop_ciInf anti bh
  unfold survivalDensity
  rw [lim.tprod_eq]
  exact lim

theorem bank_limit : Tendsto partialProduct atTop (𝓝 survivalDensity) := by
  let sectionAt := fun L => (bank L).subtype (fun q => q.val%4=3)
  have mem (q : InertPrime) (L : ℕ) : q∈sectionAt L ↔ q.val.val≤L := by
    change q∈(bank L).subtype _ ↔ _
    rw [mem_subtype,bank_mem];simp [q.property]
  have grow : Tendsto sectionAt atTop atTop := tendsto_atTop_finset_of_monotone
    (fun _ _ le q h => (mem q _).mpr (((mem q _).mp h).trans le))
    (fun q => ⟨q.val.val,(mem q _).mpr le_rfl⟩)
  apply (gap_product.comp grow).congr
  intro L
  exact prod_subtype_of_mem (fun q : Nat.Primes => 1-gapMass q.val) (fun q h => (bank_mem.mp h).2)

#print axioms gap_product
#print axioms bank_limit
end
end Arxiv.«2211.10788».NormOrderGaps
