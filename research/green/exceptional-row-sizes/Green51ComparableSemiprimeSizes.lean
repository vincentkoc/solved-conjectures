import Green51ExceptionalSizeCounts
import Green51LinearFibreSpectrum

/-! # An explicit second family of exceptional cardinalities -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Finset Green50Downsets Green51FibreGraphs Green51OneHoleRoots Green51BoundaryPairs
open Green51PossibleRootFibres Green51ReciprocalLabels
open scoped Classical Pointwise

theorem prime_factor_pair {p q c d : ℕ} (pp : p.Prime) (qp : q.Prime) (hc : 1<c) (hd : 1<d)
    (pair : c*d=p*q) : (c=p ∧ d=q) ∨ (c=q ∧ d=p) := by
  have pd : p∣c*d := pair ▸ dvd_mul_right ..
  rcases pp.dvd_mul.mp pd with l|r
  · obtain ⟨v,hv⟩ := l
    have eq : p*(v*d)=p*q := by rw [←pair,hv]; ring
    have sd := Nat.mul_left_cancel pp.pos eq
    have dq := (qp.dvd_iff_eq (by omega : d≠1)).mp (sd ▸ dvd_mul_left d v)
    exact Or.inl ⟨Nat.mul_right_cancel (by omega : 0<d) (by simpa [dq] using pair),dq.symm⟩
  · obtain ⟨v,hv⟩ := r
    have eq : p*(c*v)=p*q := by rw [←pair,hv]; ring
    have sd := Nat.mul_left_cancel pp.pos eq
    have cq := (qp.dvd_iff_eq (by omega : c≠1)).mp (sd ▸ dvd_mul_right c v)
    exact Or.inr ⟨cq.symm,Nat.mul_left_cancel (by omega : 0<c) (by simpa [cq,mul_comm p c] using pair)⟩

theorem comparable_exception {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lo : p≤q)
    (hi : q≤3*p) : Exceptional (p*q) := by
  rintro ⟨n,B,u,A,card,nz,hole,root,sm⟩
  let c := (rows A 0).card
  let d := (rows A 1).card
  have occ : Occurs (Cube n) c d := ⟨B,u,A,nz,hole,root,rfl,rfl,card ▸ sm⟩
  obtain ⟨ac,ad⟩ := occurs_allowed occ
  have two {v : ℕ} (good : Allowed v) : 1<v := by rcases good with rfl|rfl|t <;> omega
  have pair : c*d=p*q := (root_card_product nz hole root).trans card
  have gap := separation occ
  have charge : p^2+q^2+2*p^2≤4*p*q := by
    have hpq : (p:ℤ)≤q := by exact_mod_cast lo
    have hqp : (q:ℤ)≤3*p := by exact_mod_cast hi
    have prod := mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hqp)
    exact_mod_cast (show (p:ℤ)^2+(q:ℤ)^2+2*p^2≤4*p*q by nlinarith [sq_nonneg (p:ℤ)])
  have p2 := pp.two_le
  have q2 := qp.two_le
  rcases prime_factor_pair pp qp (two ac) (two ad) pair with ⟨e,f⟩|⟨e,f⟩ <;>
    rw [e,f] at gap <;> nlinarith [Nat.mul_le_mul p2 p2]

theorem outside_columns {p q X : ℕ} (pp : p.Prime) (qp : q.Prime) (large : 9<p) (ord : p≤q) :
    p*q∉primeMain X := by
  intro mem
  obtain ⟨s,hs,hmem⟩ := mem_biUnion.mp mem
  obtain ⟨r,hr,prod⟩ := mem_image.mp hmem
  obtain ⟨_,prime⟩ := Nat.mem_primesLE.mp hr
  have dp : r∣p*q := prod ▸ dvd_mul_left r s
  rcases prime.dvd_mul.mp dp with a|b
  · have eq := (pp.dvd_iff_eq prime.ne_one).mp a
    have same : s=q := Nat.mul_right_cancel prime.pos (by simpa [eq,mul_comm r q] using prod)
    have top := (small_range hs).2
    omega
  · have eq := (qp.dvd_iff_eq prime.ne_one).mp b
    have same : s=p := Nat.mul_right_cancel prime.pos (by simpa [eq] using prod)
    have top := (small_range hs).2
    omega

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.prime_factor_pair
#print axioms Green51RootSizeSieve.comparable_exception
#print axioms Green51RootSizeSieve.outside_columns
