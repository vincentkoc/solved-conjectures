import Green51LinearSignOrthogonality
import Green51GeelenEquality

/-! # Counting dual characters with one zero on a shortest odd circuit -/

open scoped Pointwise

open Finset Green50Downsets Green53ParityThreshold Green51GirthFrame Module
open scoped Classical
namespace Green51PopularHyperplanes

def zeros {n : ℕ} (C : Finset (Cube n)) (χ : Dual F (Cube n)) := C.filter fun d => χ d=0

theorem fiber_bound {n : ℕ} (C K : Finset (Cube n)) :
    (univ.filter fun χ : Dual F (Cube n) => zeros C χ=K).card ≤
      2^(n-finrank F (Submodule.span F (C : Set (Cube n)))) := by
  let S := univ.filter fun χ : Dual F (Cube n) => zeros C χ=K
  let W := Submodule.span F (C : Set (Cube n))
  by_cases empty : S.Nonempty
  · obtain ⟨ψ,hψ⟩ := empty
    have ker (χ) (hχ : χ∈S) : χ-ψ∈W.dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro x hx
      apply (show W ≤ (χ-ψ).ker from Submodule.span_le.mpr ?_) hx
      intro d hd
      change χ d-ψ d=0
      have eq := (mem_filter.mp hχ).2.trans (mem_filter.mp hψ).2.symm
      have same : χ d=0 ↔ ψ d=0 := by
        have e : d∈zeros C χ ↔ d∈zeros C ψ := eq ▸ Iff.rfl
        simpa [zeros,show d∈C from hd] using e
      have binary : ∀ u:F, u=0 ∨ u=1 := by decide
      rcases binary (χ d) with h|h
      · rw [h,same.mp h,sub_self]
      · have np : ψ d≠0 := fun hz => zero_ne_one ((same.mpr hz).symm.trans h)
        rw [h,(binary _).resolve_left np,sub_self]
    let f : S → W.dualAnnihilator := fun χ => ⟨χ.val-ψ,ker χ.val χ.property⟩
    have inj : Function.Injective f := by
      intro a b eq
      apply Subtype.ext
      exact sub_left_injective (congrArg Subtype.val eq)
    have key : S.card ≤ Fintype.card W.dualAnnihilator := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    change _ + _ = finrank F (Fin n → F) at h
    rw [finrank_fin_fun] at h
    rw [Module.card_eq_pow_finrank (K:=F)] at key
    have eq : finrank F W.dualAnnihilator = n-finrank F W := by omega
    simpa [W,eq,Green53ParityThreshold.F] using key
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp empty)).le.trans (Nat.zero_le _)

theorem single_bound {n : ℕ} {C D : Finset (Cube n)} (c : ShortestOddCircuit D C) :
    (univ.filter fun χ : Dual F (Cube n) => (zeros C χ).card=1).card ≤
      C.card*2^(n+1-C.card) := by
  let U (d : Cube n) := univ.filter fun χ : Dual F (Cube n) => zeros C χ={d}
  have sub : (univ.filter fun χ : Dual F (Cube n) => (zeros C χ).card=1) ⊆ C.biUnion U := by
    intro χ hχ
    obtain ⟨d,hd⟩ := card_eq_one.mp (mem_filter.mp hχ).2
    have mem : d∈zeros C χ := by rw [hd]; simp
    exact mem_biUnion.mpr ⟨d,(mem_filter.mp mem).1,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  have rank := circuit_rank c
  have pos := c.2.1
  obtain ⟨k,hk⟩ := pos
  have eq : n-finrank F (Submodule.span F (C : Set (Cube n)))=n+1-C.card := by omega
  calc _ ≤ _ := card_le_card sub
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _ ∈ C, 2^(n+1-C.card) := sum_le_sum fun d _ => by simpa [U,←eq] using fiber_bound C {d}
       _ = _ := by simp

theorem odd_zeros {n : ℕ} {C D : Finset (Cube n)} (c : ShortestOddCircuit D C) (χ : Dual F (Cube n)) :
    Odd (zeros C χ).card := by
  let B := C.filter (fun d => χ d≠0)
  have counts := card_filter_add_card_filter_not (s:=C) (fun d => χ d=0)
  have sums : ∑ d ∈ C, χ d=0 := by rw [←map_sum,c.2.2.1,map_zero]
  have sumB : ∑ d ∈ C, χ d=(B.card:F) := by
    rw [←nsmul_one,←sum_const]
    dsimp only [B]
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    have binary : ∀ u:F, u=0 ∨ u=1 := by decide
    rcases binary (χ d) with h|h <;> simp [h]
  rw [sumB,ZMod.natCast_eq_zero_iff] at sums
  obtain ⟨u,hu⟩ := c.2.1
  obtain ⟨v,hv⟩ := sums
  change (zeros C χ).card+B.card=C.card at counts
  rw [Nat.odd_iff]
  omega

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.zeros
#print axioms Green51PopularHyperplanes.fiber_bound
#print axioms Green51PopularHyperplanes.single_bound
#print axioms Green51PopularHyperplanes.odd_zeros
