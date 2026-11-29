import Erdos478EvenGapHalfDomination

/-! Transfer finite even-gap samples to the surviving factorial deficit in both
open halves with an arbitrary integer erasure diameter. -/
namespace Erdos478.CriticalErasures
open Finset Filter Topology PrimeSpacing HalfDeficitDensity EvenGapBlocks RobustHalves SplittingDensity
noncomputable section

def survives (b D p H : ℕ) : Prop :=
  ∀ J ∈ ({Ico 1 (p/2),Ioo (p/2) p} : Finset (Finset ℕ)),
    ∀ W : Finset (Finset ℕ), W.card≤b →
      (∀ w∈W, ∀ x∈w, ∀ y∈w, x≤y+H) →
        let S := J \ W.biUnion id
        (S.image (fun i => i.factorial % p)).card+D≤S.card

theorem survives_mono {b D p h H : ℕ} (le : h≤H) (good : survives b D p H) :
    survives b D p h := by
  intro J half W small cut
  apply good J half W small
  intro w hw x hx y hy
  exact (cut w hw x hx y hy).trans (Nat.add_le_add_left le y)

theorem good_of_sample (n b D : ℕ) : ∃ K, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ H, ¬Cluster p K (H+K) → 2*((D+b:ℕ):ℝ)<totalSample n p → survives b D p H := by
  obtain ⟨m,dom⟩ := dominated_by_halves n
  refine ⟨2*m,?_⟩
  filter_upwards [dom,eventually_gt_atTop (univ.sup (fun r : Fin m => cutoff (2*(r.val+1))))]
    with p bound big pr H sep sample
  let : Fact p.Prime := ⟨pr⟩
  have hm : D+b<halfMass m p := by
    have z := sample.trans_le (bound pr)
    exact_mod_cast (show ((D+b:ℕ):ℝ)<(halfMass m p:ℝ) by linarith)
  intro J half W card width
  have result := half_mass_survives (fun r : Fin m =>
    (le_sup (f:=fun s : Fin m => cutoff (2*(s.val+1))) (mem_univ r)).trans_lt big)
    sep J half W width
  dsimp only at result ⊢
  omega

#print axioms survives_mono
#print axioms good_of_sample
end
end Erdos478.CriticalErasures
