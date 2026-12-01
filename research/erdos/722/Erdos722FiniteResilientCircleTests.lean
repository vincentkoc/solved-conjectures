import Erdos722LabelledCircleErrorBounds

/-! Fixed labelled systems with erasure-tolerant tests and an absolute
failure count for every injection, on the upstream Fin point sets. -/
namespace Erdos722.CircleTestDistance
open Finset OnePoint SublinePencils QuadraticCircleRigidity
open scoped Classical

theorem fin_from_fields {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
    (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F] (p d n r : ℕ)
    (l : Fin ((p^d)^2+1) ≃ OnePoint K) (m : Fin (p^n+1) ≃ OnePoint L)
    (ec : Fintype.card E=p^d) (fc : Fintype.card F=p^d) (sq : Fintype.card K=(p^d)^2)
    (large : 2<p^d) (room : (r-1)*(2*p^d+4)^2<p^d*((p^d)^2+1)) :
    let q := p^d
    ∃ (D : Finset (Finset (Fin (q^2+1)))) (C : Finset (Finset (Fin (p^n+1)))),
      D.IsBlockDesign 3 (q+1) ∧ C.IsBlockDesign 3 (q+1) ∧ D.card=q*(q^2+1) ∧
      ∃ T⊆D,T.card=r*(2*q+4) ∧ ∀ u : Fin (q^2+1) ↪ Fin (p^n+1),
        0<missesFor C u D → q*(q^2+1)≤(2*q+4)*missesFor C u D ∧ r≤missesFor C u T := by
  classical
  have de := Sublines.blocks_isBlockDesign E.subtype l
  have df := Sublines.blocks_isBlockDesign F.subtype m
  rw [ec] at de
  rw [fc] at df
  obtain ⟨count,T,sub,size,det⟩ := labelled_distance_budget E F l m _ r ec large sq room
  refine ⟨_,_,de,df,count,T,sub,size,?_⟩
  intro u
  exact det u

theorem fin_resilient_circle_tests (p : ℕ) [Fact p.Prime] {d n : ℕ} (pd : 0<d) (pn : 0<n) (dv : d∣n)
    (large : 2<p^d) (r : ℕ) (room : (r-1)*(2*p^d+4)^2<p^d*((p^d)^2+1)) :
    let q := p^d
    ∃ (D : Finset (Finset (Fin (q^2+1)))) (C : Finset (Finset (Fin (p^n+1)))),
      D.IsBlockDesign 3 (q+1) ∧ C.IsBlockDesign 3 (q+1) ∧ D.card=q*(q^2+1) ∧
      ∃ T⊆D,T.card=r*(2*q+4) ∧ ∀ u : Fin (q^2+1) ↪ Fin (p^n+1),
        0<missesFor C u D → q*(q^2+1)≤(2*q+4)*missesFor C u D ∧ r≤missesFor C u T := by
  classical
  let K := GaloisField p (2*d)
  let L := GaloisField p n
  let : Fintype K := Fintype.ofFinite K
  let : Fintype L := Fintype.ofFinite L
  let q := p^d
  have sk : Fintype.card K=p^(2*d) := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card p _ (by omega)
  have sl : Fintype.card L=p^n := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card p _ pn.ne'
  have sq : Fintype.card K=q^2 := by rw [sk,mul_comm,pow_mul]
  let l := (Fintype.equivFinOfCardEq (Fintype.card_option.trans (congrArg (·+1) sq))).symm
  let m := (Fintype.equivFinOfCardEq (Fintype.card_option.trans (congrArg (·+1) sl))).symm
  obtain ⟨E,se⟩ := scalar_at_degree p pd (dvd_mul_left d 2) sk
  obtain ⟨F,sf⟩ := scalar_at_degree p pd dv sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have ec : Fintype.card E=q := by simpa only [Nat.card_eq_fintype_card] using se
  have fc : Fintype.card F=q := by simpa only [Nat.card_eq_fintype_card] using sf
  exact fin_from_fields E F p d n r l m ec fc sq large room

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.fin_from_fields
#print axioms Erdos722.CircleTestDistance.fin_resilient_circle_tests
