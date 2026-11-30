import Erdos722GreedyFreeCaps
import Erdos722DistinctDoublePowers
import Erdos722FiveExactSpectrum

/-! A single marking witnesses every failure of injectivity under doubling. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

theorem involution_cap_fixed_block {v N : ℕ} {D : DesignFamily v} (des : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) (cap : PairCap D (univ \ U))
    (e : FreePoints U ≃ ZMod N) {d : ZMod N} (nz : d≠0) (twice : d+d=0) :
    ∃ B∈D,¬B⊆U ∧ B.map (pointTurn U e d).toEmbedding=B := by
  let y := e.symm 0
  let z := e.symm d
  have ne : y.val≠z.val := fun h => nz (e.symm.injective (Subtype.ext h)).symm
  let T : Finset (Fin v) := {y.val,z.val}
  have sz : T.card=2 := by simp [T,ne]
  obtain ⟨B,⟨mem,inside⟩,_⟩ := des.2 T sz
  have byz : y.val∈B ∧ z.val∈B := ⟨inside (by simp [T]),inside (by simp [T])⟩
  have subset : T⊆B∩(univ \ U) := by
    intro x hx
    refine mem_inter.mpr ⟨inside hx,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    rcases (show x=y.val ∨ x=z.val by simpa [T] using hx) with rfl|rfl
    · exact y.property
    · exact z.property
  have eq : T=B∩(univ \ U) := eq_of_subset_of_card_le subset (sz.symm ▸ cap B mem)
  have yz : pointTurn U e d y.val=z.val := by
    rw [pointTurn,Equiv.Perm.ofSubtype_apply_coe,turn_apply]
    simp [y,z]
  have zy : pointTurn U e d z.val=y.val := by
    rw [pointTurn,Equiv.Perm.ofSubtype_apply_coe,turn_apply]
    simp [y,z,twice]
  refine ⟨B,mem,fun sub => y.property (sub byz.1),eq_of_subset_of_card_le ?_ (by simp)⟩
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
  by_cases fixed : x∈U
  · change pointTurn U e d x∈B
    rwa [pointTurn_fixed U e d fixed]
  · have hT : x∈T := eq ▸ mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨mem_univ _,fixed⟩⟩
    rcases (show x=y.val ∨ x=z.val by simpa [T] using hT) with rfl|rfl
    · exact yz.symm ▸ byz.2
    · exact zy.symm ▸ byz.1

theorem cap_forces_distinct_doubles {v N : ℕ} {D : DesignFamily v} (des : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) (cap : PairCap D (univ \ U)) (e : FreePoints U ≃ ZMod N) {S : Set (ZMod N)}
    (exactSet : ExactOnPowers D U e S) : S.InjOn (fun a => (2:ℕ) • a) := by
  intro a ha b hb eq
  by_contra ne
  have twice : (a-b)+(a-b)=0 := by rw [←two_nsmul,smul_sub,sub_eq_zero];exact eq
  obtain ⟨B,hB,out,stable⟩ := involution_cap_fixed_block des U cap e (sub_ne_zero.mpr ne) twice
  let C := B.map (pointTurn U e b).toEmbedding
  have comp : (B.map (pointTurn U e (a-b)).toEmbedding).map (pointTurn U e b).toEmbedding =
      B.map (pointTurn U e a).toEmbedding := by
    rw [map_map]
    congr 1
    apply Function.Embedding.ext
    intro x
    change (pointTurn U e b*pointTurn U e (a-b)) x=pointTurn U e a x
    rw [pointTurn,pointTurn,←map_mul,turn_mul,add_comm b,sub_add_cancel];rfl
  rw [stable] at comp
  have both : C∈copyAt D U e a ∩ copyAt D U e b :=
    mem_inter.mpr ⟨mem_map.mpr ⟨B,hB,comp.symm⟩,mem_map.mpr ⟨B,hB,rfl⟩⟩
  rw [exactSet.2 a ha b hb ne] at both
  have insideC := (mem_filter.mp both).2
  apply out
  intro x hx
  have mem : pointTurn U e b x∈U := insideC (mem_map.mpr ⟨x,hx,rfl⟩)
  exact (pointTurn U e b).injective (pointTurn_fixed U e b mem) ▸ mem

theorem exact_selected_power_spectrum (N : ℕ) (large : 23≤N) (S : Set (ZMod N)) :
    (∀ (v : ℕ) (D : DesignFamily v) (U : Finset (Fin v)),D.IsBlockDesign 2 5 → v-U.card=N →
      ∃ e : FreePoints U ≃ ZMod N,ExactOnPowers D U e S) ↔ S.InjOn (fun a => (2:ℕ) • a) := by
  constructor
  · intro all
    let v := 20*(N+5*N.choose 2+1)+1
    obtain ⟨D,des⟩ := (Five.Exact.five_spectrum v).mpr (Or.inr (Or.inl (by simp [v])))
    have room : N+5*N.choose 2<v := by dsimp [v];omega
    obtain ⟨C,size,cap⟩ := exists_pair_cap des N room
    let U := univ \ C
    have complement : univ \ U=C := by ext x;simp [U]
    have uc : U.card=v-N := by rw [show U=univ \ C from rfl,card_sdiff_of_subset (subset_univ C),
      card_univ,Fintype.card_fin,size]
    obtain ⟨e,he⟩ := all v D U des (by omega)
    exact cap_forces_distinct_doubles des U (complement.symm ▸ cap) e he
  · intro inj v D U des count
    obtain ⟨e,all⟩ := one_labelling_for_distinct_doubles des U count large
    exact ⟨e,all S inj⟩

#print axioms involution_cap_fixed_block
#print axioms cap_forces_distinct_doubles
#print axioms exact_selected_power_spectrum
end
end Erdos722.CyclicPacking
