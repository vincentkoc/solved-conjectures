import Green33DefectOneOddQuotients
import Green33DefectOneDyadicQuotients

/-! A defect-one basis forces the even member of the consecutive
pair m,m+1 to be a power of two. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect Green33ReflectionRigidity Green33TorsionDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem odd_root (j e n:ℕ) (ord:n=2^j*e) (odd:Odd n):n=e:=by
  cases j with
  | zero=>simpa only [pow_zero,one_mul] using ord
  | succ j=>
    rw [pow_succ',mul_assoc] at ord
    have h:=Nat.odd_iff.mp odd
    omega

theorem binary_parameter (D:Finset G) (m:ℕ) (large:3≤ m) (k:D.card=2*m+1)
    (stable:reflectedPart D 0=D) (full:D+D=univ) (ord:Fintype.card G=2*(m*(m+1))):
    ∃ j:ℕ,m=2^j ∨ m+1=2^j:=by
  obtain ⟨j,e,oe,fm⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : m≠0)
  obtain ⟨l,f,of',fn'⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : m+1≠0)
  have em:e∣m:=fm ▸ dvd_mul_left _ _
  have fn:f∣m+1:=fn' ▸ dvd_mul_left _ _
  have d1:e∣Fintype.card G:=by rw [ord];exact em.trans ((dvd_mul_right ..).trans (dvd_mul_left ..))
  have d2:f∣Fintype.card G:=by rw [ord];exact fn.trans ((dvd_mul_left ..).trans (dvd_mul_left ..))
  obtain ⟨S,sc⟩:=quotient_of_size e G d1
  obtain ⟨T,tc⟩:=quotient_of_size f G d2
  let E:=G⧸S
  let F:=G⧸T
  let _ : Fintype E:=Fintype.ofFinite E
  let _ : Fintype F:=Fintype.ofFinite F
  have ce:Fintype.card E=e:=by rw [←Nat.card_eq_fintype_card];exact sc
  have cf:Fintype.card F=f:=by rw [←Nat.card_eq_fintype_card];exact tc
  obtain ⟨π,sur⟩:=dyadic_quotient (twoTorsion G).card 1 0 le_rfl (by rw [ord];exact dvd_mul_right ..) (by simp)
  obtain ⟨P⟩:=parity_data D m k ord stable full π sur
  have size:D.card^2=2*Fintype.card G+1:=by rw [k,ord];ring
  have h:=odd_quotients D m large k stable full size π sur P (QuotientAddGroup.mk' S) (QuotientAddGroup.mk' T)
    (QuotientAddGroup.mk'_surjective S) (QuotientAddGroup.mk'_surjective T)
    (ce ▸ oe) (cf ▸ of') (ce ▸ em) (cf ▸ fn)
  change (Fintype.card E=m → Fintype.card F=1) ∧ (Fintype.card F=m+1 → Fintype.card E=1) at h
  rw [ce,cf] at h
  rcases Nat.even_or_odd m with even|odd
  · have on:Odd (m+1):=even.add_odd odd_one
    have one:=h.2 (odd_root l f (m+1) fn' on).symm
    exact ⟨j,Or.inl (by simpa only [one,mul_one] using fm)⟩
  have one:=h.1 (odd_root j e m fm odd).symm
  exact ⟨l,Or.inr (by simpa only [one,mul_one] using fn')⟩

#print axioms binary_parameter
end
end Green33FiniteDefectOne
