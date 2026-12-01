import FernandesAlignedPairs
import FernandesDiagonalGraphs

/-! Exact count on the diagonal by separating the unique automorphism graphs. -/

set_option pp.fullNames true

namespace Arxiv.«2605.12342».GeneratingPairs

open Equiv.Perm Subgroup

abbrev succeeds {m n : ℕ} (p : Candidates m n) := generates p.val.1 p.val.2

def successEquiv {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    GenPair (gammaSubgroup m n) ≃ {p : Candidates m n // succeeds p} where
  toFun p := ⟨⟨p.val,components_generate hm hn _ _ p.property⟩,p.property⟩
  invFun p := ⟨p.val.val,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def graphLift {n : ℕ} (e : Sym n ≃* Sym n) (x : Sym n) : gammaSubgroup n n :=
  ⟨(x,e x),(mem_equal_sign _).mpr (aut_sign e x).symm⟩

def graphPair {n : ℕ} (hn : 5 ≤ n) :
    (Sym n ≃* Sym n) × GenPair (Sym n) → {p : Candidates n n // ¬succeeds p} := fun ⟨e,p⟩ =>
  have h₂ : generates (e p.val.1) (e p.val.2) := by
    change closure ({e.toMonoidHom p.val.1,e.toMonoidHom p.val.2}:Set (Sym n))=⊤
    rw [← pair_image e.toMonoidHom p.val.1 p.val.2,p.property,← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr e.surjective
  ⟨⟨(graphLift e p.val.1,graphLift e p.val.2),p.property,h₂⟩,
    on_graph_fails (by omega) (e:=e) rfl rfl⟩

noncomputable def failureEquiv {n : ℕ} (hn : 5 ≤ n) :
    (Sym n ≃* Sym n) × GenPair (Sym n) ≃ {p : Candidates n n // ¬succeeds p} := by
  refine Equiv.ofBijective (graphPair hn) ⟨?_,?_⟩
  · rintro ⟨e,p⟩ ⟨f,q⟩ h
    have hp : p=q := Subtype.ext (Prod.ext
      (congrArg (fun v => v.val.val.1.val.1) h) (congrArg (fun v => v.val.val.2.val.1) h))
    subst q
    have he : e=f := aut_ext_pair p.property
      (congrArg (fun v => v.val.val.1.val.2) h) (congrArg (fun v => v.val.val.2.val.2) h)
    subst f
    rfl
  · rintro ⟨p,hp⟩
    obtain ⟨e,he,_⟩ := (diagonal_obstruction hn p.property.1 p.property.2).mp hp
    refine ⟨(e,⟨(p.val.1.val.1,p.val.2.val.1),p.property.1⟩),?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl he.1))
      (Subtype.ext (Prod.ext rfl he.2))))

theorem diagonal_count {n : ℕ} (hn : 5 ≤ n) :
    3*Nat.card (GenPair (gammaSubgroup n n))+
      3*Nat.card (Sym n ≃* Sym n)*Nat.card (GenPair (Sym n))=Nat.card (GenPair (Sym n))^2 := by
  classical
  have ha := Nat.card_congr (Equiv.sumCompl (succeeds (m:=n) (n:=n)))
  rw [Nat.card_sum,← Nat.card_congr (successEquiv (by omega : 2 ≤ n) (by omega : 2 ≤ n)),
    ← Nat.card_congr (failureEquiv hn),Nat.card_prod] at ha
  have hb := projected_count (by omega : 2 ≤ n) (by omega : 2 ≤ n)
  rw [← ha] at hb
  linarith [hb]

#print axioms Arxiv.«2605.12342».GeneratingPairs.failureEquiv
#print axioms Arxiv.«2605.12342».GeneratingPairs.diagonal_count

end Arxiv.«2605.12342».GeneratingPairs
