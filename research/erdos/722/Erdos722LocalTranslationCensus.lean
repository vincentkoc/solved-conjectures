import Erdos722LatinFixedRows

/-! # Exact local translation counts for all sixteen support patterns -/
namespace Erdos722.FourSymbolTranslations
open LatinFillings PathTransport

/-- Number of fixed labelled order-four Latin cubes by translation support size. -/
def fixedAtWeight : ℕ → ℕ
  | 0 => 55296
  | 1 => 0
  | 2 => 5760
  | 3 => 768
  | _ => 1536

private def reducedAtWeight : ℕ → ℕ
  | 0 => 64
  | 1 => 0
  | 2 => 60
  | 3 => 24
  | _ => 144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem census : ∀ m : Pattern, tableMass m=reducedAtWeight (weight m) := by decide +kernel

theorem fixed_cubes (u : Word) : Nat.card {q // ShiftFixed u q}=fixedAtWeight (weight (pattern (pack u))) := by
  have count := fixed_from_rows u
  have numbers : ∀ m : Pattern, 864*reducedAtWeight (weight m)=3^weight m*fixedAtWeight (weight m) := by
    decide +kernel
  rw [census,numbers] at count
  exact Nat.eq_of_mul_eq_mul_left (by positivity) count

theorem fixed_fibre_cubes (t : Assignment) : Nat.card {q // fixedBy t q}=
    fixedAtWeight (weight (pattern (pack (fun j => symbolDirection (t j))))) := by
  rw [←fixed_cubes]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fibre_fixed_iff t))

#print axioms fixedAtWeight
#print axioms fixed_cubes
#print axioms fixed_fibre_cubes
end Erdos722.FourSymbolTranslations
