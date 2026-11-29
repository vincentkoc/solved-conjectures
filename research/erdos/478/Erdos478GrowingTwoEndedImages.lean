import Erdos478RetainedEndPrimes
import Erdos478CriticalEndImages

/-! # Growing global factorial deficits with simultaneous exact and almost-full end images -/
namespace Erdos478.EndWindows
open Finset Real Filter Topology RationalStarts SplittingDensity
open scoped Classical
noncomputable section

/-- On the same sequence of primes, the global deficit grows, the shorter
two-ended images are exactly full after the forced deletion, and the longer
two-ended images have a uniform power saving in their relative excess loss. -/
theorem growing_deficits_two_ends (m : ℕ) (hm : 0<m) (v u b : ℕ → ℝ)
    (hv : ∀ n,0<v n) (vv : ∀ n,3*v n<1) (hu : ∀ n,0≤u n)
    (hb : ∀ n,0<b n) (sub : ∀ n,2*u n+b n<1) :
    ∃ P : ℕ → ℕ, StrictMono P ∧ ∀ n, let p := P n
      p.Prime ∧ m∣p-1 ∧ ((Ico 1 p).image (fun i => i.factorial%p)).card+((n+2).choose 2-1)≤p-1 ∧
      (∀ k∈Ico 2 (n+2), (endpoints k p).card=k) ∧
      (∀ H : ℕ, 0<H → H+1<p → (H:ℝ)≤(p:ℝ)^(v n) → (endValues p H).card=2*H) ∧
      (∀ H : ℕ, 0<H → H+1<p → (H:ℝ)≤(p:ℝ)^(u n) →
        ((2*H-(endValues p H).card:ℕ):ℝ)*(p:ℝ)^(b n)<H) := by
  let W (n p : ℕ) := (HeightStage n m (1/2) 0 0 p ∧
      ¬Excess (powerCut (v n)) (powerWeight (v n)) p) ∧
      ¬Excess (powerCut (u n)) (powerWeight (b n)) p
  have many (n : ℕ) : Many (W n) := by
    have base : Many (HeightStage n m (1/2) 0 0) :=
      fun _ => stage_many n m hm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have vn := hv n
    have vc := vv n
    have un := hu n
    have bn := hb n
    have sc := sub n
    exact retain_ends (retain_ends base vn.le (by linarith) vn.le (by linarith) (by linarith))
      un (by linarith) bn.le (by linarith) sc
  obtain ⟨P,mono,stage⟩ := staged_sequence many
  refine ⟨P,mono,?_⟩
  intro n
  obtain ⟨pr,⟨prev,exactEnds⟩,nearEnds⟩ := stage n
  obtain ⟨⟨⟨sat,_⟩,_⟩,_⟩ := prev
  exact ⟨pr,sat.1,sat.2.2,sat.2.1,fun _ h top bound => (at_good_prime pr exactEnds h top bound).2 bound,
    fun _ h top bound => (at_good_prime pr nearEnds h top bound).1⟩

#print axioms growing_deficits_two_ends
end
end Erdos478.EndWindows
