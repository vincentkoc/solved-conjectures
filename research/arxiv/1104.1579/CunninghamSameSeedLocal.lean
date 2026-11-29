import CunninghamSameSeedForms
import CunninghamPairedGaps

/-! The same-seed forms have a local obstruction exactly at mixed odd depths. -/
namespace CunninghamChain.SameSeedPatterns
open Finset ArtinPrimitiveRootsConjecture

def EvenSide (T : Finset Site) (b : Bool) := ∀ i, (b,i) ∈ T → Even i

private def row {q : ℕ} (x : ZMod q) (w : Site) :=
  if w.1 then (2:ZMod q)^w.2*(x+2)-1 else (2:ZMod q)^w.2*x+1

private theorem cast_row (q n : ℕ) (w : Site) :
    ((slope w*n+intercept w : ℕ):ZMod q)=row (n:ZMod q) w := by
  rcases w with ⟨b,i⟩
  have hi : 1≤2*(2:ℕ)^i := by
    have : 0<(2:ℕ)^i := by positivity
    omega
  cases b <;> simp [slope,intercept,row,Nat.cast_sub hi] <;> ring

private theorem primitive_even {q : ℕ} (hs : q∈S 2) (hq : 2<q) {i : ℕ} (he : Even i) :
    (2:ZMod q)^i*2≠1 := by
  intro eq
  have ho : orderOf (2:ZMod q)=q-1 := by simpa using hs.2
  have dvd := orderOf_dvd_of_pow_eq_one (show (2:ZMod q)^(i+1)=1 by simpa [pow_succ] using eq)
  rw [ho] at dvd
  obtain ⟨a,ha⟩ := hs.1.even_sub_one (by omega)
  obtain ⟨b,hb⟩ := he
  obtain ⟨c,hc⟩ := dvd
  rw [ha,add_mul,hb] at hc
  omega

theorem locally_admissible (T : Finset Site) (side : EvenSide T true ∨ EvenSide T false)
    (q : ℕ) (prime : q.Prime) : ∃ n : ℕ, ∀ w∈T, ¬q∣slope w*n+intercept w := by
  let : Fact q.Prime := ⟨prime⟩
  suffices safe : ∃ x : ZMod q, ∀ w∈T, row x w≠0 by
    obtain ⟨x,hx⟩ := safe
    obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective x
    refine ⟨n,fun w hw h => hx w hw ?_⟩
    simpa only [cast_row,hn] using (ZMod.natCast_eq_zero_iff ..).mpr h
  by_cases two : q=2
  · subst q
    refine ⟨0,fun ⟨b,i⟩ _ => ?_⟩
    cases b <;> simp [row,show (2:ZMod 2)=0 by exact_mod_cast ((ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2))]
  have qbig : 2<q := lt_of_le_of_ne prime.two_le (Ne.symm two)
  by_cases hs : q∈S 2
  · rcases side with first | second
    · refine ⟨0,fun ⟨b,i⟩ hi => ?_⟩
      cases b
      · simp [row]
      · simpa [row,sub_ne_zero] using primitive_even hs qbig (first i hi)
    · refine ⟨-2,fun ⟨b,i⟩ hi => ?_⟩
      cases b
      · have hh := primitive_even hs qbig (second i hi)
        simp only [row,Bool.false_eq_true,if_false]
        intro z
        apply hh
        linear_combination -z
      · simp [row]
  · obtain ⟨a,ha⟩ := PairedGaps.local_nonprimitive 0 q prime qbig hs
    refine ⟨a-2,fun ⟨b,i⟩ _ => ?_⟩
    cases b
    · simp only [row,Bool.false_eq_true,if_false]
      intro z
      apply (ha i).2
      push_cast
      linear_combination z
    · simpa [row,sub_ne_zero] using (ha i).1

#print axioms locally_admissible
end CunninghamChain.SameSeedPatterns
