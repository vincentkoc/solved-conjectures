import Erdos478OrderedGapWindows
import Mathlib.Data.Fin.VecNotation

/-! The explicit fourteen prime lengths in the interval from 23 through 79. -/
namespace Erdos478.FrobeniusCertificates
open StoppedGaps

def intervalTable : Fin 14 → Nat.Primes :=
  ![⟨23,by decide⟩,
    ⟨29,by decide⟩,
    ⟨31,by decide⟩,
    ⟨37,by decide⟩,
    ⟨41,by decide⟩,
    ⟨43,by decide⟩,
    ⟨47,by decide⟩,
    ⟨53,by decide⟩,
    ⟨59,by decide⟩,
    ⟨61,by decide⟩,
    ⟨67,by decide⟩,
    ⟨71,by decide⟩,
    ⟨73,by decide⟩,
    ⟨79,by decide⟩]

/-- Only the first fourteen entries are used. -/
def intervalSchedule (i : ℕ) : Nat.Primes :=
  if h : i<14 then intervalTable ⟨i,h⟩ else ⟨79,by decide⟩

theorem interval_at {i : ℕ} (h : i<14) : intervalSchedule i=intervalTable ⟨i,h⟩ := dif_pos h

theorem interval_ordered : ordered intervalSchedule 14 := by
  have sorted : ∀ a b : Fin 14,a<b → (intervalTable a).val<(intervalTable b).val := by decide +kernel
  intro i j ij jj
  simpa only [interval_at (lt_trans ij jj),interval_at jj] using
    sorted ⟨i,lt_trans ij jj⟩ ⟨j,jj⟩ ij

theorem interval_bounds (i : ℕ) (hi : i<14) :
    23≤(intervalSchedule i).val ∧ (intervalSchedule i).val≤79 := by
  have limits : ∀ j : Fin 14,23≤(intervalTable j).val ∧ (intervalTable j).val≤79 := by decide +kernel
  simpa only [interval_at hi] using limits ⟨i,hi⟩

theorem interval_covers (k : ℕ) :
    (∃ i<14,(intervalSchedule i).val=k) ↔ k.Prime ∧ 23≤k ∧ k≤79 := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(intervalSchedule i).property,interval_bounds i hi⟩
  · rintro ⟨p,lo,up⟩
    have find : ∀ a : Fin 80,a.val.Prime → 23≤a.val → ∃ j : Fin 14,(intervalTable j).val=a.val := by decide +kernel
    obtain ⟨j,eq⟩ := find ⟨k,by omega⟩ p lo
    exact ⟨j.val,j.isLt,by simpa only [interval_at j.isLt] using eq⟩

#print axioms interval_ordered
#print axioms interval_covers
end Erdos478.FrobeniusCertificates
