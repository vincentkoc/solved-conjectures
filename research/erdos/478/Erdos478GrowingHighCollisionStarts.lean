import Erdos478SaturatedStartHeights
import Erdos478RationalStartExponents
import Erdos478SimultaneousWindowMoments

/-! # Growing global deficits with high rational lifts and exactly filled anchored windows -/
namespace Erdos478.RationalStarts
open Finset Real Filter Topology PrimeSpacing PowerIntervals WindowAverage SplittingDensity
open scoped Classical
noncomputable section

private theorem growing_stages (m : ℕ) (hm : 0<m) (s b e : ℕ → ℝ)
    (hs : ∀ n,0<s n) (ss : ∀ n,s n<1) (hb : ∀ n,0≤b n) (bb : ∀ n,b n<1)
    (he : ∀ n,0≤e n) (ee : ∀ n,e n<1) :
    ∃ P : ℕ → ℕ, StrictMono P ∧ ∀ n, (P n).Prime ∧ HeightStage n m (s n) (b n) (e n) (P n) := by
  have above (n N : ℕ) : ∃ p>N, p.Prime ∧ HeightStage n m (s n) (b n) (e n) p := by
    let α : ℝ := 1/2
    have ha : 0<α := by norm_num [α]
    have grow := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    obtain ⟨X,large,count⟩ := ((grow.eventually_gt_atTop (N+1)).and
      (stage_many n m hm (hs n) (ss n) (hb n) (bb n) (he n) (ee n) ha (by norm_num [α]))).exists
    change (N+1:ℝ)<(X:ℝ)^α at large
    have pos : 0<(X:ℝ)^α := by linarith [Nat.cast_nonneg (α:=ℝ) N]
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp (pos.trans_le count))
    change p∈(Nat.primesLE X).filter _ at hp
    obtain ⟨mem,gt,ok⟩ := mem_filter.mp hp
    have lt : (N:ℝ)<p := by linarith
    exact ⟨p,by exact_mod_cast lt,(Nat.mem_primesLE.mp mem).2,ok⟩
  let next (n N : ℕ) := Nat.find (above n N)
  let rule (n N : ℕ) := Nat.find_spec (above n N)
  let P : ℕ → ℕ := Nat.rec (next 0 0) (fun n p => next (n+1) p)
  refine ⟨P,strictMono_nat_of_lt_succ (fun n => (rule (n+1) (P n)).1),?_⟩
  intro n
  cases n with
  | zero => exact (rule 0 0).2
  | succ n => exact (rule (n+1) (P n)).2

/-- All exponents can vary with the stage. The rational-height restriction
covers every canonical collision, including those beyond the saturated gaps. -/
theorem growing_deficits_high_starts (m : ℕ) (hm : 0<m) (s b e : ℕ → ℝ)
    (hs : ∀ n,0<s n) (ss : ∀ n,s n<1) (hb : ∀ n,0≤b n) (bb : ∀ n,b n<1)
    (he : ∀ n,0≤e n) (ee : ∀ n,e n<1) :
    ∃ P : ℕ → ℕ, StrictMono P ∧ ∀ n, let p := P n
      p.Prime ∧ m∣p-1 ∧ ((Ico 1 p).image (fun i => i.factorial%p)).card+((n+2).choose 2-1)≤p-1 ∧
      (∀ k∈Ico 2 (n+2), (endpoints k p).card=k) ∧ (¬Cluster p (n+1) ⌊(p:ℝ)^(s n)⌋₊) ∧
      (∀ a H : ℕ, 1≤a → a+H<p → (((pairEnergy p a H).choose 2:ℕ):ℝ)*(p:ℝ)^(b n)≤(H:ℝ)^5) ∧
      (∀ i k : ℕ, Collision p i k → ∀ (a : ℤ) (v : ℕ), 0<v → (a:ZMod p)=(v:ZMod p)*i →
        (p:ℝ)^(e n)<(((a.natAbs+1)*v*k^2:ℕ):ℝ)) ∧
      (∀ i H : ℕ, 1 ≤ i → i+H<p → ∀ (a : ℤ) (v : ℕ), 0<v → (a:ZMod p)=(v:ZMod p)*i →
        (((a.natAbs+1+v*H)*v*H^2:ℕ):ℝ)≤(p:ℝ)^(e n) →
          ((Icc i (i+H)).image (fun j => j.factorial%p)).card=H+1) := by
  obtain ⟨P,mono,stages⟩ := growing_stages m hm s b e hs ss hb bb he ee
  refine ⟨P,mono,?_⟩
  intro n
  obtain ⟨pr,⟨⟨sat,sep⟩,moment⟩,large⟩ := stages n
  refine ⟨pr,sat.1,sat.2.2,sat.2.1,sep,fun _ _ ha top => power_window_moments pr moment ha top,?_,?_⟩
  · intro i k h a v hv lift
    by_contra! bad
    exact large ⟨i,k,h,collision_two_le pr h,a,v,hv,lift,Nat.le_floor bad⟩
  · intro i H hi top a v hv lift cost
    exact anchored_image pr large a hv lift hi top (Nat.le_floor cost)

#print axioms growing_deficits_high_starts
end
end Erdos478.RationalStarts
