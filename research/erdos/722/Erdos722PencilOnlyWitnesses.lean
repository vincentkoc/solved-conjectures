import Erdos722PrescribedTenCircleTests
import Erdos722EmbeddingScalarSquares

/-! Into degree 2 modulo 4, at least six, an injection can preserve the
entire prescribed pencil and miss every off-pole block. Both its source
pole and its value there can be specified independently. -/
namespace Erdos722.OffPencil
open Finset Matrix OnePoint TransversalGrids SublinePencils SublineEmbeddings ErasedDirections
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2] [CharP L 2]

omit [CharP K 2] [DecidableEq K] in
theorem proper_scalar_field (E : Subfield K) (smaller : Nat.card E<Fintype.card K) : E≠⊤ := by
  intro eq
  have size := Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
  rw [Nat.card_eq_fintype_card (α:=K),←eq] at size
  omega

theorem pencil_only_embeddings {n : ℕ} (even : 2∣n) (miss : ¬4∣n) (large : 2<n)
    (sk : Fintype.card K=16) (sl : Fintype.card L=2^n) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
      (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ (t : OnePoint K) (s : OnePoint L),∃ f : OnePoint K ↪ OnePoint L,f t=s ∧
        ((design E).filter (fun A ↦ A.map f∈design F))=poleBlocks E t ∧
        (poleBlocks E t).card=20 ∧ ((design E).filter (fun A ↦ A.map f∉design F)).card=48 := by
  classical
  obtain ⟨E,F,se,sf,de,df,law⟩ := five_block_embedding_family even sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have ec : Fintype.card E=4 := by simpa only [Nat.card_eq_fintype_card] using se
  have fc : Fintype.card F=4 := by simpa only [Nat.card_eq_fintype_card] using sf
  obtain ⟨w,wind⟩ := outside_axis (proper_scalar_field E (by rw [se,sk];decide)) (one_ne_zero : (1:K)≠0)
  obtain ⟨W,Wind⟩ := outside_axis (proper_scalar_field F (by rw [sf,sl];exact Nat.pow_lt_pow_right (by decide : 1<2) large)) (one_ne_zero : (1:L)≠0)
  have ba := scalar_square_basis E (by rw [ec,sk]) 0 1 w one_ne_zero wind
  obtain ⟨e⟩ := Fintype.card_eq.mp (ec.trans fc.symm)
  obtain ⟨v,top,grid⟩ := grid_injection E F e 0 1 w 0 1 W ba (point_injective F 0 1 W one_ne_zero Wind)
  have pencil := normalized_grid_completion E F ec 0 1 w ba v top grid
  refine ⟨E,F,de,df,?_⟩
  intro t s
  obtain ⟨a,ha⟩ := frame_to_infty t
  obtain ⟨b,hb⟩ := frame_to_infty s
  let f := changeCharts a v b⁻¹
  have hit : f t=s := by change b⁻¹ • v (a • t)=s;rw [ha,top,←hb,inv_smul_smul]
  have pen : mapsPencil E F f t := maps_changeCharts E F a v b⁻¹ t (ha ▸ pencil)
  have atPole : a⁻¹ • (∞ : OnePoint K)=t := by rw [←ha,inv_smul_smul]
  have pass := (pointed_grid_iff E F ec a⁻¹ 0 1 w ba f).mpr (atPole ▸ pen)
  have dich := pencil_acceptance_dichotomy E F ec a⁻¹ 0 1 w ba f pass
  obtain ⟨z,zt⟩ : ∃ z : OnePoint K,z≠t := by
    cases t with
    | infty => exact ⟨↑(0:K),coe_ne_infty _⟩
    | coe x => exact ⟨∞,infty_ne_coe _⟩
  have cnt := (law t z zt.symm).1
  rw [if_neg miss] at cnt
  rcases dich with ⟨all,_⟩|⟨good,size⟩
  · have every (B : Finset (OnePoint K)) (dm : B∈design E) : B.map f∈design F :=
      (mem_filter.mp (show B∈(design E).filter (fun A ↦ A.map f∈design F) by rw [all];exact dm)).2
    have yes : Nonempty {u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil E F u z} :=
      ⟨⟨f,pen,fun B dm _ ↦ every B dm⟩⟩
    exact (Nat.ne_of_gt (Nat.card_pos_iff.mpr ⟨yes,inferInstance⟩) cnt).elim
  · rw [atPole] at good
    have ord : Fintype.card (OnePoint K)=4^2+1 := Fintype.card_option.trans (congrArg (·+1) sk)
    have counts := quadratic_design_counts (q:=4) (by decide) ord (design E) de t
    have sum := card_filter_add_card_filter_not (s:=design E) (fun A ↦ A.map f∈design F)
    rw [size,counts.1] at sum
    exact ⟨f,hit,good,counts.2.1,by omega⟩

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.pencil_only_embeddings
