import Erdos722DisjointProbeFamilies

/-! # Separate edit budgets for disjoint scalar direction spaces -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def charged (S : Finset (Block d)) (q : Block d → Quasigroup) (a : Fibre) :=
  S.filter fun B => ¬blind B (q B) a

theorem scalar_budget (S : Finset (Block d)) (q : Block d → Quasigroup) (a : Fibre)
    (U : Submodule (ZMod 2) (Cube d)) (diag : ∀ B∈S, Diagonal (q B).val)
    (trace : ∀ f, (∀ B∈S,Period (q B) (restriction B (probe f a))) ↔ f∈(restrictionMap U).ker) :
    Module.finrank (ZMod 2) U ≤ 2*(charged S q a).card := by
  let T := charged S q a
  let H (B : Block d) := (IndexTwoMotions.periods (q B)).comap ((restriction B).comp (probeMap a))
  have eq : (restrictionMap U).ker = ⨅ B : T,H B.val := by
    ext f
    rw [←trace,AddSubgroup.mem_iInf]
    constructor
    · exact fun pass B => pass B.val (mem_filter.mp B.prop).1
    · intro pass B hb
      by_cases h : blind B (q B) a
      · exact h f
      · exact pass ⟨B,mem_filter.mpr ⟨hb,h⟩⟩
  have small (B : T) : (H B.val).index ≤ 4 := by
    let P := IndexTwoMotions.periods (q B.val)
    have le : (H B.val).index ≤ P.index := by
      rw [show (H B.val).index=P.relIndex ((restriction B.val).comp (probeMap a)).range from AddSubgroup.index_comap ..]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero P.index_ne_zero_of_finite) (AddSubgroup.relIndex_dvd_index_of_normal ..)
    exact le.trans (local_index_le_four _ ((diagonal_iff _).mp (diag B.val (mem_filter.mp B.prop).1)))
  have bound : 2^Module.finrank (ZMod 2) U ≤ 2^(2*T.card) := by
    calc
      _ = (restrictionMap U).ker.index := (restriction_index _).symm
      _ ≤ ∏ B : T,(H B.val).index := eq ▸ AddSubgroup.index_iInf_le _
      _ ≤ ∏ _B : T,4 := prod_le_prod' fun B _ => small B
      _ = _ := by simp [pow_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound

theorem changed_trace (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d) (v : Datum d) :
    v∈survivors hd g b ↔ ∀ B∈changed (cosets g u) b,Period (gaugePull g B (b B)) (restriction B v) := by
  rw [survived_iff hd g u]
  refine ⟨fun h B _ => h B,fun pass B => ?_⟩
  by_cases h : B∈changed (cosets g u) b
  · exact pass B h
  · have eq : b B=cosets g u B := by by_contra neq;exact h (mem_changed.mpr (Ne.symm neq))
    rw [eq]
    exact (survived_iff hd g u _ v).mp ((centre_points hd g u _).mpr ⟨v,rfl⟩) B

theorem probe_flat_iff (c a : Fibre) (U : Submodule (ZMod 2) (Cube d)) (f : Module.Dual (ZMod 2) (Cube d)) :
    Flat c U (probe f a) ↔ dot c a=0 ∨ f∈(restrictionMap U).ker := by
  rw [flat_iff]
  by_cases zero : dot c a=0
  · simp only [zero,true_or,iff_true]
    intro x _
    change slope c (probe f a) x=0
    simp [probe_slope,zero]
  · rw [or_iff_right zero]
    constructor
    · intro h
      apply LinearMap.ext
      intro x
      exact (mul_eq_zero.mp ((probe_slope c a f x).symm.trans (h x.prop))).resolve_right zero
    · intro h x hx
      change slope c (probe f a) x=0
      rw [probe_slope,(vanishing_iff U x).2 hx f h,zero_mul]

theorem disjoint_lower (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e) (U V : Submodule (ZMod 2) (Cube d)) (dis : Disjoint U V)
    (hit : automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=
      slopeGroup g c U ⊓ slopeGroup g e V) :
    (Module.finrank (ZMod 2) U+1)/2 + (Module.finrank (ZMod 2) V+1)/2 ≤ (changed (cosets g u) b).card := by
  let S := changed (cosets g u) b
  let q (B : Block d) := gaugePull g B (b B)
  obtain ⟨l,r,cl,el,cr,er⟩ := (show ∀ i j : Fibre,i≠0 → j≠0 → i≠j →
    ∃ l r : Fibre,dot i l=1 ∧ dot j l=0 ∧ dot i r=0 ∧ dot j r=1 by decide +kernel) c e hc he ne
  have test (v : Datum d) : (∀ B∈S,Period (q B) (restriction B v)) ↔ Flat c U v ∧ Flat e V v := by
    rw [←changed_trace hd g u b,←field_mem_slope g c U,←field_mem_slope g e V,←Subgroup.mem_inf,←hit,
      Subgroup.mem_inf,and_iff_right ((centre_points hd g u _).mpr ⟨v,rfl⟩)]
    rfl
  have left (f) : (∀ B∈S,Period (q B) (restriction B (probe f l))) ↔ f∈(restrictionMap U).ker := by
    rw [test,probe_flat_iff,probe_flat_iff,cl,el]
    simp
  have right (f) : (∀ B∈S,Period (q B) (restriction B (probe f r))) ↔ f∈(restrictionMap V).ker := by
    rw [test,probe_flat_iff,probe_flat_iff,cr,er]
    simp
  have diag (B) (h : B∈S) : Diagonal (q B).val := (diagonal_iff _).2 fun w => by
    have pass := (test (fun _ => w)).2 ⟨flat_const c U w,flat_const e V w⟩ B h
    simpa only [constant_restrict] using pass
  have apart : Disjoint (charged S q l) (charged S q r) := by
    apply disjoint_left.mpr
    intro B hl hr
    obtain ⟨hb,nl⟩ := mem_filter.mp hl
    exact (one_blind dis B (q B) (diag B hb) l r (fun f hf => (left f).2 hf B hb)
      (fun f hf => (right f).2 hf B hb)).elim nl (mem_filter.mp hr).2
  have sz := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
    charged S q l ∪ charged S q r ⊆ S)
  rw [card_union_of_disjoint apart] at sz
  have x := scalar_budget S q l U diag left
  have y := scalar_budget S q r V diag right
  change _≤S.card
  omega

#print axioms scalar_budget
#print axioms disjoint_lower
end
end Erdos722.DiagonalPeriods
