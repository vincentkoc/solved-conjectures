import Green33DefectOneBinaryDivisors
import Green33DefectOneParityData

/-! After the odd factors have been excluded, the binary bound leaves
m=3,4,7,8. Their cyclic quotients have incompatible character values. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
private theorem onto_prime (p:ℕ) [Fact p.Prime] (dv:p∣Fintype.card G):
    ∃ φ:G→+ZMod p,Function.Surjective φ:=by
  obtain ⟨S,ct⟩:=quotient_of_size p G dv
  let e:(G⧸S)≃+ZMod p:=(zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card ct)).symm.trans (ZMod.ringEquivCongr ct).toAddEquiv
  exact ⟨e.toAddMonoidHom.comp (QuotientAddGroup.mk' S),e.surjective.comp (QuotientAddGroup.mk'_surjective S)⟩

private theorem nonsquare (v:ℤ) (h:v^2=15 ∨ v^2=17 ∨ v^2=19):False:=by
  have cap:v^2≤19:=by omega
  have lo:-4≤v:=by
    by_contra! bad;nlinarith only [cap,mul_nonneg (show 0≤ -v-5 by omega) (show 0≤ -v+5 by omega)]
  have hi:v≤4:=by
    by_contra! bad;nlinarith only [cap,mul_nonneg (show 0≤v-5 by omega) (show 0≤v+5 by omega)]
  interval_cases v <;> norm_num at h

theorem parameter_exclusion (D:Finset G) (m:ℕ) (large:3≤ m) (k:D.card=2*m+1) (stable:reflectedPart D 0=D)
    (full:D+D=univ) (ord:Fintype.card G=2*(m*(m+1))) (pure:∃ j:ℕ,m=2^j ∨ m+1=2^j):False:=by
  have size:D.card^2=2*Fintype.card G+1:=by rw [k,ord];ring
  have odd:D.card%2=1:=by omega
  obtain ⟨small,four⟩:=binary_restriction D stable full odd size (by omega)
  obtain ⟨j,cases⟩:=pure
  have low:j≤3:=by
    by_contra! high
    have dv:16∣2^j:=pow_dvd_pow 2 (show 4≤j by omega)
    apply small
    rw [ord]
    rcases cases with eq|eq
    · have md:16∣m:=eq ▸ dv
      obtain ⟨v,h⟩:=md;exact ⟨v*(m+1),by rw [h];ring⟩
    have nd:16∣m+1:=eq ▸ dv
    obtain ⟨v,h⟩:=nd;exact ⟨m*v,by rw [h];ring⟩
  have values:m=3 ∨ m=4 ∨ m=7 ∨ m=8:=by interval_cases j <;> norm_num at cases <;> omega
  rcases values with rfl|rfl|big
  · obtain ⟨φ,onto⟩:=onto_prime (G:=G) 3 (by rw [ord];decide)
    obtain ⟨P⟩:=character_profile D stable full odd size φ onto (Or.inr (odd_kills_binary _ (by rw [ZMod.card];decide)))
    rw [k] at P;exact ternary_seven P
  · let _ : Fact (Nat.Prime 5):=⟨by decide⟩
    obtain ⟨φ,onto⟩:=onto_prime (G:=G) 5 (by rw [ord];decide)
    obtain ⟨P⟩:=character_profile D stable full odd size φ onto (Or.inr (odd_kills_binary _ (by rw [ZMod.card];decide)))
    rw [k] at P;exact quintic_nine P
  have dv:16∣Fintype.card G:=by rw [ord];rcases big with rfl|rfl <;> decide
  obtain ⟨v,h⟩:=four dv
  rw [k] at h;push_cast at h
  apply nonsquare v;rcases big with rfl|rfl <;> omega

#print axioms parameter_exclusion
end
end Green33FiniteDefectOne
