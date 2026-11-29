import CunninghamFixedProgressionSieve

/-! Restricting the forbidden residues beyond an arbitrary cutoff keeps
the finite sieve and its density exact on a partial final band. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset BrunBlocks
open scoped Classical
noncomputable section

def clip (z : ℕ) (B : (q : ℕ) → Finset (ZMod q)) (q : ℕ) : Finset (ZMod q) :=
  if q≤z then B q else ∅

def partialSurvivors (x H z W : ℕ) (a : ZMod W) (B : (q : ℕ) → Finset (ZMod q)) :=
  (sample x W a).filter fun p => ∀ q∈z.primesLE \ H.primesLE, (p:ZMod q)∉B q

def partialDensity (H z : ℕ) (B : (q : ℕ) → Finset (ZMod q)) : ℝ :=
  ∏ q∈z.primesLE \ H.primesLE, (1-((B q).card:ℝ)/q.totient)

theorem clipped_survivors {x H J z W : ℕ} (hH : 0<H) (hz : z≤level H J)
    (a : ZMod W) (B : (q : ℕ) → Finset (ZMod q)) :
    survivors x H J W a (clip z B)=partialSurvivors x H z W a B := by
  ext p
  simp only [survivors,partialSurvivors,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro all q mem bad
    obtain ⟨qz,qp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp mem).1
    have lo : H<q := lt_of_not_ge (fun small => (mem_sdiff.mp mem).2 (Nat.mem_primesLE.mpr ⟨small,qp⟩))
    obtain ⟨i,bandq⟩ := band_cover (J:=J) qp lo (qz.trans hz)
    have h : q∈hits (band H i) (clip z B) p := mem_filter.mpr ⟨bandq,by simpa [clip,qz] using bad⟩
    exact (notMem_empty q ((card_eq_zero.mp (all i)) ▸ h))
  · intro all i
    apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro q hit
    obtain ⟨bandq,cl⟩ := mem_filter.mp hit
    have wide : q∈bandPrimes H J := union_bands hH J ▸ mem_biUnion.mpr ⟨i,mem_univ _,bandq⟩
    obtain ⟨qp,lo,_⟩ := mem_bandPrimes.mp wide
    by_cases qz : q≤z
    · apply all q (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨qz,qp⟩,fun h => lo.not_ge (Nat.mem_primesLE.mp h).1⟩)
      simpa [clip,qz] using cl
    · simp [clip,qz] at cl

theorem clipped_density {H J z : ℕ} (hz : z≤level H J) (B : (q : ℕ) → Finset (ZMod q)) :
    (∏ q∈bandPrimes H J,(1-((clip z B q).card:ℝ)/q.totient))=partialDensity H z B := by
  have sub : z.primesLE \ H.primesLE ⊆ bandPrimes H J :=
    sdiff_subset_sdiff (Nat.primesLE_mono hz) (Subset.refl _)
  let f (q : ℕ) : ℝ := 1-((clip z B q).card:ℝ)/q.totient
  calc
    _ = ∏ q∈z.primesLE \ H.primesLE,f q := (prod_subset sub (by
      intro q large small
      obtain ⟨qp,lo,_⟩ := mem_bandPrimes.mp large
      have no : ¬ q≤z := fun le => small (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le,qp⟩,
        fun h => lo.not_ge (Nat.mem_primesLE.mp h).1⟩)
      simp [f,clip,no])).symm
    _ = _ := prod_congr rfl (fun q h => by simp [f,clip,(Nat.mem_primesLE.mp (mem_sdiff.mp h).1).1])

#print axioms clipped_survivors
#print axioms clipped_density
end
end CunninghamChain.PrimeModulusSieve
