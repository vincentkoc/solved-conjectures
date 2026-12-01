import HosoyaNontrivialSparseRows

/-! A single increasing sequence of prime rows works for every fixed
cutoff and every required number of distinct prime factors. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Finset Filter
open scoped Topology Classical
noncomputable section

def primeColumns (r : ℕ) := (Finset.range r).filter (fun a => (cell a (r-1-a)).Prime)

theorem prime_columns_sparse (r : ℕ) : primeColumns r⊆sparseColumns 0 2 r := by
  intro a ha
  obtain ⟨ar,pr⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨ar,?_⟩
  have sub := Finset.card_filter_le (s:=(cell a (r-1-a)).primeFactors) (0<·)
  rw [pr.primeFactors,Finset.card_singleton] at sub
  simpa only [bigFactors,pr.primeFactors] using sub.trans_lt (by decide : 1<2)

theorem sparse_mono {B C k l : ℕ} (bc : B≤C) (kl : k≤l) (r : ℕ) :
    sparseColumns B k r⊆sparseColumns C l r := by
  intro a ha
  obtain ⟨ar,small⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨ar,lt_of_le_of_lt ?_ (small.trans_le kl)⟩
  apply Finset.card_le_card
  intro p hp
  obtain ⟨mem,gt⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨mem,bc.trans_lt gt⟩

theorem prime_row_sequence : ∃ R : ℕ → ℕ, StrictMono R ∧
    (∀ n,(R n).Prime ∧ R n%3=2 ∧ 7∣lucasFibonacciSum (R n-3) ∧ 7<lucasFibonacciSum (R n-3)) ∧
    (∀ B k : ℕ,Tendsto (fun n => ((sparseColumns B k (R n)).card:ℝ)/(Nat.cast (R n) : ℝ)) atTop (𝓝 0)) ∧
    Tendsto (fun n => ((primeColumns (R n)).card:ℝ)/(Nat.cast (R n) : ℝ)) atTop (𝓝 0) := by
  choose next gt prime residue seven proper bound using
    (fun n m : ℕ => prime_rows n n m (show 0<1/((n:ℝ)+1) by positivity))
  let R : ℕ → ℕ := Nat.rec (next 0 8) (fun n prior => next (n+1) prior)
  have idx (n : ℕ) : ∃ m,R n=next n m := by
    cases n with
    | zero => exact ⟨8,rfl⟩
    | succ n => exact ⟨R n,rfl⟩
  have props (n : ℕ) : (R n).Prime ∧ R n%3=2 ∧ 7∣lucasFibonacciSum (R n-3) ∧
      7<lucasFibonacciSum (R n-3) := by
    obtain ⟨m,h⟩ := idx n
    rw [h];exact ⟨prime n m,residue n m,seven n m,proper n m⟩
  have limits (B k : ℕ) : Tendsto (fun (n : ℕ) => ((sparseColumns B k (R n)).card:ℝ)/(Nat.cast (R n) : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop (max B k)] with n hn
    obtain ⟨m,h⟩ := idx n
    have card := Finset.card_le_card (sparse_mono (by omega : B≤n) (by omega : k≤n) (R n))
    have pp : 0<(Nat.cast (R n) : ℝ) := by exact_mod_cast (props n).1.pos
    apply (div_le_iff₀ pp).mpr
    rw [h] at card ⊢
    exact (Nat.cast_le.mpr card).trans (bound n m).le
  refine ⟨R,strictMono_nat_of_lt_succ (fun n => gt (n+1) (R n)),props,limits,?_⟩
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ (limits 0 2)
  exact Eventually.of_forall (fun n => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (prime_columns_sparse (R n)))) (by positivity))

#print axioms prime_columns_sparse
#print axioms prime_row_sequence
end
end Arxiv.«2211.10788».DeterminantRows
