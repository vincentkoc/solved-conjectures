import Erdos478PrimeSieveIteration

/-! Finite systems of ordinary reduced residues give inner approximations
to the prime-length digit criterion with fraction arbitrarily close to one. -/

namespace Erdos478.PrimeLengthSieve
open Finset
open scoped Classical
noncomputable section

private theorem not_mem_of_missed {B : Type*} [Fintype B] {s : Finset B} {u : B}
    (hu : u∈missedValues s) : u∉s := (mem_sdiff.mp hu).2

def admittedResidues {M : ℕ} [NeZero M] (s : Finset (ZMod M)ˣ) : Finset ℕ :=
  (missedValues s).map ⟨fun u : (ZMod M)ˣ => (u:ZMod M).val,fun _ _ h => Units.ext (ZMod.val_injective M h)⟩

theorem admitted_residues_valid {M : ℕ} [NeZero M] {s : Finset (ZMod M)ˣ}
    {a : ℕ} (ha : a∈admittedResidues s) : a<M ∧ a.Coprime M := by
  obtain ⟨u,_,rfl⟩ := mem_map.mp ha
  exact ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime u⟩

theorem admitted_residues_certify {M : ℕ} [NeZero M] {s : Finset (ZMod M)ˣ}
    (sound : survivorsSound s) {k : ℕ} (ha : k%M∈admittedResidues s) : digitCertified k := by
  obtain ⟨u,hu,he⟩ := mem_map.mp ha
  change (u:ZMod M).val=k%M at he
  have eq : (k:ZMod M)=(u:ZMod M) := ZMod.val_injective M (by rw [ZMod.val_natCast,he])
  have hk : k.Coprime M := (ZMod.isUnit_iff_coprime k M).mp (eq ▸ u.isUnit)
  have eu : ZMod.unitOfCoprime k hk=u := Units.ext (by simpa only [ZMod.coe_unitOfCoprime] using eq)
  apply sound k hk
  rw [eu]
  exact not_mem_of_missed hu

theorem admitted_residues_fraction {M : ℕ} [NeZero M] (s : Finset (ZMod M)ˣ) :
    (admittedResidues s).card*(1/(M.totient:ℝ))=1-survivorFraction s := by
  have total := missed_values_card s
  rw [ZMod.card_units_eq_totient] at total
  have realTotal := congrArg (Nat.cast : ℕ → ℝ) total
  push_cast at realTotal
  have pos : 0<(M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  rw [admittedResidues,card_map,survivorFraction]
  field_simp
  linarith

theorem finite_digit_certificates {ε : ℝ} (pos : 0<ε) :
    ∃ (M : ℕ) (_ : NeZero M) (s : Finset ℕ),
      (∀ a∈s, a<M ∧ a.Coprime M) ∧ (∀ k, k%M∈s → digitCertified k) ∧
      1-ε<s.card*(1/(M.totient:ℝ)) := by
  obtain ⟨n,s,sound,bound⟩ := small_sieve_stage pos
  refine ⟨factorialMod n,inferInstance,admittedResidues s,fun _ h => admitted_residues_valid h,
    fun _ h => admitted_residues_certify sound h,?_⟩
  rw [admitted_residues_fraction]
  linarith

#print axioms admittedResidues
#print axioms admitted_residues_valid
#print axioms admitted_residues_certify
#print axioms admitted_residues_fraction
#print axioms finite_digit_certificates
end
end Erdos478.PrimeLengthSieve
