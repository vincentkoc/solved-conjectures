import Erdos478PowerMomentExceptions
import Erdos478SaturatedSeparatedPrimes

/-! # Many completely split primes also satisfy the simultaneous moment bound -/
namespace Erdos478.PrimeSpacing
open Filter Real Finset PowerIntervals
open scoped Classical
noncomputable section

private theorem witness_mem {W : ℕ → Prop} {r : ℝ} {p X : ℕ} :
    p∈witnesses W r X ↔ p∈Nat.primesLE X ∧ (X:ℝ)^r<p ∧ W p := by
  simp only [witnesses,mem_filter]

/-- A polynomially sparse exceptional set can be removed while retaining
arbitrarily high fixed power counts on every sufficiently large power interval. -/
theorem retain_power_moments (W : ℕ → Prop)
    (many : ∀ r : ℝ, 0<r → r<1 → ∀ᶠ X : ℕ in atTop, (X:ℝ)^r≤(witnesses W r X).card)
    {b α : ℝ} (hb : 0≤b) (hb' : b<1) (ha : 0<α) (ha' : α<1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^α≤(witnesses (fun p => W p ∧ PowerMoment b p) α X).card := by
  let r := (max b α+1)/2
  have high : max b α<r := by dsimp [r];have := max_lt hb' ha';linarith
  have br := (le_max_left b α).trans_lt high
  have ar := (le_max_right b α).trans_lt high
  have r1 : r<1 := by dsimp [r];have := max_lt hb' ha';linarith
  have grow := (tendsto_rpow_atTop (sub_pos.mpr ar)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,many r (ha.trans ar) r1,power_exceptions_sparse hb br,
    grow.eventually_ge_atTop 2] with X hx old few room
  let G := witnesses (fun p => W p ∧ PowerMoment b p) α X
  let E := powerExceptions b X
  have x1 : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have pos := zero_lt_one.trans_le x1
  have cover : witnesses W r X⊆G∪E := by
    intro p hp
    obtain ⟨mem,above,ok⟩ := witness_mem.mp hp
    by_cases good : PowerMoment b p
    · exact mem_union_left _ (witness_mem.mpr ⟨mem,(rpow_le_rpow_of_exponent_le x1 ar.le).trans_lt above,ok,good⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,good⟩)
  have counts : ((witnesses W r X).card:ℝ)≤G.card+E.card := by
    exact_mod_cast (card_le_card cover).trans (card_union_le ..)
  have prod : 2*(X:ℝ)^α≤(X:ℝ)^r := by
    rw [show r=(r-α)+α by ring,Real.rpow_add pos]
    exact mul_le_mul_of_nonneg_right room (Real.rpow_nonneg pos.le _)
  change (E.card:ℝ)≤(X:ℝ)^r/2 at few
  change (X:ℝ)^α≤(G.card:ℝ)
  linarith only [old,few,counts,prod]

theorem saturated_moment_primes (L m : ℕ) (hm : 0<m) {s b α : ℝ}
    (hs : 0<s) (hs' : s<1) (hb : 0≤b) (hb' : b<1) (ha : 0<α) (ha' : α<1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^α≤(witnesses (fun p =>
        (SaturatedGaps L m p ∧ ¬Cluster p (L+1) ⌊(p:ℝ)^s⌋₊) ∧ PowerMoment b p) α X).card :=
  retain_power_moments _ (fun _ => saturated_fixed_gaps L m hm hs hs') hb hb' ha ha'

/-- At stage n the deficit grows at least quadratically in n. The exponents
in the separation and in the all-window second-moment bound can vary independently. -/
theorem growing_moment_sequence (m : ℕ) (hm : 0<m) (s b : ℕ → ℝ)
    (hs : ∀ n,0<s n) (hs' : ∀ n,s n<1) (hb : ∀ n,0≤b n) (hb' : ∀ n,b n<1) :
    ∃ P : ℕ → ℕ, StrictMono P ∧ ∀ n, (P n).Prime ∧
      (SaturatedGaps n m (P n) ∧ ¬Cluster (P n) (n+1) ⌊(P n:ℝ)^(s n)⌋₊) ∧ PowerMoment (b n) (P n) := by
  have above (n N : ℕ) : ∃ p>N, p.Prime ∧ (SaturatedGaps n m p ∧ ¬Cluster p (n+1) ⌊(p:ℝ)^(s n)⌋₊) ∧ PowerMoment (b n) p := by
    let α : ℝ := 1/2
    have ha : 0<α := by norm_num [α]
    have grow := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    obtain ⟨X,large,count⟩ := ((grow.eventually_gt_atTop (N+1)).and
      (saturated_moment_primes n m hm (hs n) (hs' n) (hb n) (hb' n) ha (by norm_num [α]))).exists
    change (N+1:ℝ)<(X:ℝ)^α at large
    have positive : 0<(X:ℝ)^α := by linarith [Nat.cast_nonneg (α:=ℝ) N]
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp (positive.trans_le count))
    obtain ⟨mem,gt,rest⟩ := witness_mem.mp hp
    have lt : (N:ℝ)<p := by linarith
    exact ⟨p,by exact_mod_cast lt,(Nat.mem_primesLE.mp mem).2,rest⟩
  let next (n N : ℕ) := Nat.find (above n N)
  have step (n N : ℕ) := Nat.find_spec (above n N)
  let P : ℕ → ℕ := Nat.rec (next 0 0) (fun n p => next (n+1) p)
  refine ⟨P,strictMono_nat_of_lt_succ (fun n => (step (n+1) (P n)).1),?_⟩
  intro n
  cases n with
  | zero => exact (step 0 0).2
  | succ n => exact (step (n+1) (P n)).2

#print axioms retain_power_moments
#print axioms saturated_moment_primes
#print axioms growing_moment_sequence
end
end Erdos478.PrimeSpacing
