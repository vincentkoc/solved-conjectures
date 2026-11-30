import Erdos722ComplementPermutationFibre
import Erdos722MarkedFibreIndependence

/-! Untouched block pairs have an exact uniform image on the unexposed
points. This gives the main term in the second moment without enumerating
four-block configurations. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson PoissonOverlap
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem ambient_target_frequency {k : ℕ} {s : Finset X × Finset X}
    (src : s∈ambientPairs X k) (Q : Finset (Finset X × Finset X)) (sub : Q⊆ambientPairs X k) :
    (ambientPairs X k).card * (univ.filter (fun g : Perm X => pairRelabel g s∈Q)).card =
      Q.card*(Fintype.card X).factorial := by
  let V := univ.filter (fun g : Perm X => pairRelabel g s∈Q)
  have into : ∀ g∈V, pairRelabel g s∈Q := fun _ h => (mem_filter.mp h).2
  have fibre (t : Finset X × Finset X) (ht : t∈Q) :
      V.filter (fun g => pairRelabel g s=t) = pairFibre s.1 t.1 s.2 t.2 := by
    ext g
    simp only [V, mem_filter, mem_univ, true_and, pairFibre, imageFibre, Prod.ext_iff]
    change ((pairRelabel g s∈Q) ∧ (s.1.map g.toEmbedding=t.1 ∧ s.2.map g.toEmbedding=t.2)) ↔ _
    constructor
    · exact fun h => h.2
    · intro h
      have eq : pairRelabel g s=t := Prod.ext h.1 h.2
      exact ⟨eq ▸ ht, h⟩
  change (ambientPairs X k).card*V.card=_
  calc
    _ = ∑ t∈Q, (ambientPairs X k).card*(V.filter fun g => pairRelabel g s=t).card := by
      rw [←mul_sum, ←card_eq_sum_card_fiberwise into]
    _ = ∑ _t∈Q, (Fintype.card X).factorial := by
      apply sum_congr rfl
      intro t ht
      rw [fibre t ht, uniform_marked_fibre_size src (sub ht)]
    _ = _ := by simp

private theorem cut_ambient {U : Finset X} {s : Finset X × Finset X} {k : ℕ}
    (src : s∈ambientPairs X k) (ha : s.1⊆Uᶜ) (hb : s.2⊆Uᶜ) :
    (cutComplement U s.1, cutComplement U s.2)∈ambientPairs ↥(Uᶜ) k := by
  obtain ⟨sa,sb,ab⟩ := mem_ambientPairs.mp src
  have ca := complement_cut_restores U s.1 ha
  have cb := complement_cut_restores U s.2 hb
  apply mem_ambientPairs.mpr
  refine ⟨(by simpa only [card_map] using (congrArg Finset.card ca).trans sa),
    (by simpa only [card_map] using (congrArg Finset.card cb).trans sb), ?_⟩
  rw [←ca, ←cb, disjoint_map] at ab
  exact ab

theorem outside_pair_frequency {U : Finset X} (g : Perm X) {k : ℕ} {s : Finset X × Finset X}
    (src : s∈ambientPairs X k) (ha : s.1⊆Uᶜ) (hb : s.2⊆Uᶜ) (T : Finset (Finset X × Finset X)) :
    (ambientPairs ↥(Uᶜ) k).card * ((pinnedFibre U g).filter (fun h => pairRelabel h s∈T)).card ≤
      T.card*(pinnedFibre U g).card := by
  let L := (liftComplementSet U g).prodMap (liftComplementSet U g)
  let v := (cutComplement U s.1, cutComplement U s.2)
  let Q := (ambientPairs ↥(Uᶜ) k).filter fun t => L t∈T
  have shape : v∈ambientPairs ↥(Uᶜ) k := cut_ambient src ha hb
  have small : Q.card≤T.card := by
    rw [←card_map (f:=L)]
    exact card_le_card fun t ht => by
      obtain ⟨a,h,rfl⟩ := mem_map.mp ht
      exact (mem_filter.mp h).2
  have trans (u : Perm ↥(Uᶜ)) : pairRelabel (extendOnComplement U g u) s = L (pairRelabel u v) :=
    Prod.ext (complement_transport U s.1 ha g u) (complement_transport U s.2 hb g u)
  have cnt : ((pinnedFibre U g).filter (fun h => pairRelabel h s∈T)).card =
      (univ.filter (fun u : Perm ↥(Uᶜ) => pairRelabel u v∈Q)).card := by
    rw [←complement_parametrization, filter_map, card_map]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply, trans, Q]
    exact (and_iff_right ((ambient_preserved u k v).mp shape)).symm
  rw [cnt, ambient_target_frequency shape Q (filter_subset ..), pinned_fibre_card,
    Fintype.card_coe, card_compl]
  exact Nat.mul_le_mul_right _ small

#print axioms ambient_target_frequency
#print axioms outside_pair_frequency
end
end Erdos722.DenseRegularCollisions
