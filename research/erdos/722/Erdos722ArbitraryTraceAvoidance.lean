import Erdos722CyclicMatchAvoidance
import Erdos722SteinerTraceFlags

/-! A random free-point labelling avoids all external matches simultaneously
for every prescribed long-cycle permutation. The marked set is arbitrary. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking
open scoped Classical BigOperators
noncomputable section

def traceCost (v u t k : ℕ) : ℝ :=
  ∑ r : Fin t,(u.choose r.val:ℝ)*(incidenceNumber v t k r.val:ℝ)^2*matchCost (v-u) k (k-r.val)

abbrev LowTraces {v : ℕ} (U : Finset (Fin v)) (t : ℕ) :=
  (r : Fin t) × (U.powersetCard r.val)

theorem common_free_points {v t k : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign t k)
    (U : Finset (Fin v)) {A B : Finset (Fin v)} (hA : A∈D) (hB : B∈D) (ne : A≠B) :
    ((freeBlock U A)∩(freeBlock U B)).card≤t-1 := by
  have small : (A∩B).card<t := by
    by_contra! many
    obtain ⟨S,h,sz⟩ := exists_subset_card_eq many
    exact ne ((design.2 S sz).unique ⟨hA,h.trans inter_subset_left⟩ ⟨hB,h.trans inter_subset_right⟩)
  let F := freeBlock U A∩freeBlock U B
  have sub : F.image Subtype.val⊆A∩B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_subtype.mp a,mem_subtype.mp b⟩
  have bound := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at bound
  exact bound.trans (by omega)

theorem external_avoidance {T : Type*} [Fintype T] {v t k : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (tk : t≤k) (U : Finset (Fin v))
    (τ : T → Perm (FreePoints U)) (long : ∀ j,LongCycles (τ j) (t-1))
    (self : ∀ j E,E∈D → ¬E⊆U → ∀ g,¬translateMatch (freeBlock U E) (freeBlock U E) (τ j) g)
    (room : 4*k≤v-U.card) (positive : 0<v-U.card)
    (budget : (Fintype.card T:ℝ)*traceCost v U.card t k<1) :
    ∃ g : Perm (FreePoints U),∀ j,∀ A∈D,∀ B∈D,¬A⊆U → A∩U=B∩U →
      ¬translateMatch (freeBlock U A) (freeBlock U B) (τ j) g := by
  classical
  let X := FreePoints U
  let L := LowTraces U t
  let P (l : L) := ↥(traceFibre D U l.2.val)
  let I := T × ((l : L) × (P l × P l))
  let A (i : I) := freeSide D U i.2.1.2.val i.2.2.1
  let B (i : I) := freeSide D U i.2.1.2.val i.2.2.2
  have rk (l : L) : l.2.val.card=l.1.val := (mem_powersetCard.mp l.2.property).2
  have sa (i : I) : (A i).card=k-i.2.1.1.val :=
    (freeSide_size design U _ _).trans (by rw [rk])
  have sb (i : I) : (B i).card=k-i.2.1.1.val :=
    (freeSide_size design U _ _).trans (by rw [rk])
  have sizes (l : L) : Fintype.card (P l) ≤ incidenceNumber v t k l.1.val := by
    exact (traceFibre_size design tk U l.2.val ((rk l).le.trans l.1.isLt.le)).trans_eq
      (congrArg (incidenceNumber v t k) (rk l))
  let c (l : L) := matchCost (v-U.card) k (k-l.1.val)
  have rowcost : (∑ l : L,(Fintype.card (P l):ℝ)^2*c l)≤traceCost v U.card t k := by
    calc
      _≤∑ l : L,(incidenceNumber v t k l.1.val:ℝ)^2*c l := by
        apply sum_le_sum
        intro l _
        apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (sizes l)) _)
        dsimp [c,matchCost]
        positivity
      _=_ := by
        rw [Fintype.sum_sigma]
        simp only [c,sum_const,card_univ,Fintype.card_coe,card_powersetCard,nsmul_eq_mul,traceCost,mul_assoc]
  have total : (∑ i : I,matchCost (Fintype.card X) k (A i).card)<1 := by
    have base : Fintype.card X=v-U.card := by simp [X]
    simp only [sa,base]
    change (∑ i : T × ((l : L) × (P l × P l)),c i.2.1)<1
    rw [sum_within_rows P c]
    exact (mul_le_mul_of_nonneg_left rowcost (Nat.cast_nonneg _)).trans_lt budget
  have rule (i : I) : LongCycles (τ i.1) ((A i)∩(B i)).card ∨ ∀ g,¬translateMatch (A i) (B i) (τ i.1) g := by
    let E := i.2.2.1.val
    let F := i.2.2.2.val
    have hem := (mem_filter.mp i.2.2.1.property).1
    have hfm := (mem_filter.mp i.2.2.2.property).1
    by_cases eq : E=F
    · right
      have out : ¬E⊆U := by
        intro sub
        have tr : E∩U=i.2.1.2.val := (mem_filter.mp i.2.2.1.property).2
        rw [inter_eq_left.mpr sub] at tr
        have sz := (congrArg card tr).trans (rk _)
        have totalE := design.1 E hem
        have low := i.2.1.1.isLt
        omega
      change ∀ g,¬translateMatch (freeBlock U E) (freeBlock U F) (τ i.1) g
      rw [←eq]
      exact self _ _ hem out
    · exact Or.inl (fun C n le => long _ C n (le.trans (common_free_points design U hem hfm eq)))
  obtain ⟨g,good⟩ := avoid_matches A B (fun i => τ i.1) k rule
    (fun i => (sa i).trans (sb i).symm) (fun i => (sa i).le.trans (Nat.sub_le ..))
    (by simpa [X,freePoints_card] using room) (by simpa [X,freePoints_card] using positive) total
  refine ⟨g,?_⟩
  intro j E e F f outside trace hit
  by_cases low : (E∩U).card<t
  · let l : L := ⟨⟨(E∩U).card,low⟩,E∩U,mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩
    let a : P l := ⟨E,mem_filter.mpr ⟨e,rfl⟩⟩
    let b : P l := ⟨F,mem_filter.mpr ⟨f,trace.symm⟩⟩
    exact good (j,⟨l,a,b⟩) hit
  · obtain ⟨S,sub,size⟩ := exists_subset_card_eq (le_of_not_gt low)
    have eq : E=F := (design.2 S size).unique ⟨e,sub.trans inter_subset_left⟩
      ⟨f,(sub.trans_eq trace).trans inter_subset_left⟩
    subst F
    exact self j E e outside g hit

#print axioms common_free_points
#print axioms external_avoidance
end
end Erdos722.CyclicPacking
