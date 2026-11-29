import ThetaLateClassWitness
import ThetaTypicalLeastPrime

/-! Many theta-selected primes survive a power cutoff in every reduced class of almost all moduli. -/
namespace Arxiv.«2501.03234».ThetaPrimeWindowPopulation
open Filter Finset Real ThetaPrimeClassBV ThetaProgressionIncidence
open scoped Classical
noncomputable section

def window (P : ℕ → Prop) (X q : ℕ) (a : ZMod q) (y : ℝ) :=
  (Nat.primesLE X).filter (fun p : ℕ => (p:ZMod q)=a ∧ ¬P p ∧ y<p)

theorem late (P : ℕ → Prop) {X q : ℕ} (hq : 0<q) (a : (ZMod q)ˣ) {y : ℝ}
    (hqX : 8*q≤X.primeCounting) (hy : 8*y≤X.primeCounting)
    (hcount : (X.primeCounting:ℝ)/(2*q.totient)≤ selectedCount P X q a) :
    (X.primeCounting:ℝ)/(4*q.totient)≤(window P X q a y).card := by
  let : NeZero q := ⟨hq.ne'⟩
  let Z := X.primeCounting/8
  let b := (a:ZMod q).val
  let E := {p : ℕ | p.Prime ∧ (p:ZMod q)=(a:ZMod q) ∧ p≤(X:ℝ) ∧ ¬P p}
  let B := pair 0 Z q q b b
  let W := window P X q a y
  have hsub : E⊆((B∪W:Finset ℕ):Set ℕ) := by
    intro p hp
    obtain ⟨hpr,hr,hp,hP⟩ := hp
    have hp' : p≤X := Nat.cast_le.mp hp
    apply Finset.mem_union.mpr
    by_cases h : y<p
    · exact Or.inr (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp',hpr⟩,hr,hP,h⟩)
    · apply Or.inl
      have hp1 : 8*(p:ℝ)≤X.primeCounting := by linarith only [hy,le_of_not_gt h]
      have hz : p≤Z := by
        have h' : 8*p≤X.primeCounting := by exact_mod_cast hp1
        dsimp [Z];omega
      have hm : p%q=b := by rw [←ZMod.val_natCast q p,hr]
      simp [B,pair,hm,hz]
  have hnum : selectedCount P X q a≤B.card+W.card := by
    apply le_trans _ (Finset.card_union_le B W)
    simpa only [selectedCount,E,Set.ncard_coe_finset] using Set.ncard_le_ncard hsub
  have hsmall := pair_count 0 Z q q b b hq hq
  rw [Nat.lcm_self] at hsmall
  change (B.card:ℝ)≤(Z:ℝ)/q+1 at hsmall
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hA := mul_le_mul_of_nonneg_right hsmall hq'.le
  rw [add_mul,div_mul_cancel₀ _ hq'.ne',one_mul] at hA
  have hB := mul_le_mul_of_nonneg_left (show (q.totient:ℝ)≤q by exact_mod_cast Nat.totient_le q) (Nat.cast_nonneg B.card)
  have hZ : (Z:ℝ)*8≤X.primeCounting := by exact_mod_cast Nat.div_mul_le_self X.primeCounting 8
  have hQ : 8*(q:ℝ)≤X.primeCounting := by exact_mod_cast hqX
  have hC := (div_le_iff₀ (show 0<2*(q.totient:ℝ) by positivity)).mp
    (hcount.trans (show (selectedCount P X q a:ℝ)≤B.card+W.card by exact_mod_cast hnum))
  apply (div_le_iff₀ (show 0<4*(q.totient:ℝ) by positivity)).mpr
  change (X.primeCounting:ℝ)≤(W.card:ℝ)*(4*q.totient)
  nlinarith only [hA,hB,hZ,hQ,hC]

theorem level (H : Ordinary) {P : ℕ → Prop} (hP : Sparse P)
    {θ v A : ℝ} (hθ : θ<1/2) (hv : v<1) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,
      let Q := ⌊(X:ℝ)^θ⌋₊
      ∃ D⊆Icc 1 Q,(D.card:ℝ)≤K*Q/(log X)^A ∧
        ∀ q∈Icc 1 Q,q∉D → ∀ a : (ZMod q)ˣ,
          (X.primeCounting:ℝ)/(4*q.totient)≤(window P X q a ((X:ℝ)^v)).card := by
  obtain ⟨K,hK,H⟩ := ThetaPrimeClassCoverage.from_sparse H hθ hA hP
  refine ⟨K,hK,?_⟩
  filter_upwards [H,ThetaLateClassWitness.lower (show θ<1 by linarith),ThetaLateClassWitness.lower hv]
    with X hh hsize hy
  obtain ⟨D,hD,hbound,hgood⟩ := hh
  refine ⟨D,hD,hbound,?_⟩
  intro q hq hnot a
  have hq' := (show (q:ℝ)≤(⌊(X:ℝ)^θ⌋₊:ℕ) by exact_mod_cast (Finset.mem_Icc.mp hq).2).trans
    (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _ ) _))
  have h := (mul_le_mul_of_nonneg_left hq' (by norm_num : (0:ℝ)≤8)).trans hsize
  exact late P (Finset.mem_Icc.mp hq).1 a (by exact_mod_cast h) hy (hgood q hq hnot a)

#print axioms late
#print axioms level
end
end Arxiv.«2501.03234».ThetaPrimeWindowPopulation