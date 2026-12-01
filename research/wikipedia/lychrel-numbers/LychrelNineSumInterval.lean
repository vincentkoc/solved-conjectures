import LychrelRunDelay

/-! A pair summing to nine can be chosen in ten ways. Zero columns at both ends
reset the carries, producing an interval of opposing nines after the first step. -/
namespace LychrelNumbers.NineRuns

private theorem nine_interval {d a b : ℕ} (C : Columns d) (hb : b ≤ d)
    (reset : C.sum a = 0) (nine : ∀ i, a < i → i < b → C.sum i = 9)
    {j : ℕ} (hlo : a < j) (hhi : j < b) : C.out j = 9 := by
  have zero : ∀ t, a < t → t ≤ b → C.carry t = 0 := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro ha ht
      have hnext := C.next t (by omega)
      by_cases eq : t=a
      · subst t
        rw [reset] at hnext
        have := C.carry_le a (by omega)
        omega
      · have s := nine t (by omega) (by omega)
        have c := ih (by omega) (by omega)
        omega
  unfold Columns.out
  rw [nine _ hlo hhi,zero _ hlo (by omega)]

theorem seeded_run {n a b : ℕ} (hb : b < width n)
    (left : (columns n).sum a=0) (right : (columns n).sum b=0)
    (nine : ∀ i, a < i → i < b → (columns n).sum i=9) :
    Run (lychrelStep n) (a+2) b := by
  let d := width n
  let C := columns n
  have w : width (lychrelStep n) = d + C.carry d := width_step n
  have e := C.carry_le d (by omega)
  change b < d at hb
  refine ⟨by omega,?_⟩
  intro j hlow hhigh
  have l : C.out j=9 := nine_interval C hb.le left nine (by omega) hhigh
  have r0 : C.sum (d-1-b) = 0 := (C.symmetric b hb).trans right
  have middle (i : ℕ) (h1 : d-1-b < i) (h2 : i < d-1-a) : C.sum i = 9 := by
    have sym := C.symmetric i (by omega)
    exact sym.symm.trans (nine _ (by omega) (by omega))
  have r : C.out (d+C.carry d-1-j) = 9 := nine_interval C (a:=d-1-b) (b:=d-1-a)
    (by omega) r0 middle (by omega) (by omega)
  change digit (lychrelStep n) j=9 ∧ digit (lychrelStep n) (width (lychrelStep n)-1-j)=9
  rw [w]
  exact ⟨(output_digit _ _).symm.trans l,(output_digit _ _).symm.trans r⟩

theorem seeded_delay {n a b k : ℕ} (hb : b < width n) (left : (columns n).sum a=0)
    (right : (columns n).sum b=0) (nine : ∀ i, a < i → i < b → (columns n).sum i=9)
    (space : a+2+2*k < b) : ¬ IsPalindrome10 (lychrelStep^[k+2] n) := by
  rw [Function.iterate_succ_apply]
  exact original_delay (seeded_run hb left right nine) space

#print axioms LychrelNumbers.NineRuns.seeded_run
#print axioms LychrelNumbers.NineRuns.seeded_delay
end LychrelNumbers.NineRuns
