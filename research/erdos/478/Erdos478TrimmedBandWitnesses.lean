import Erdos478ClippedRootProducts
import Erdos478OrderedGapWindows

/-! A deterministic bridge from a clipped sum to distinct upper endpoints
after every observation-dependent deletion of whole gap lengths. -/
namespace Erdos478.TrimmedGaps
open Finset StoppedGaps GapBands SplittingDensity
open scoped Classical
noncomputable section

def survives (S : Finset Nat.Primes) (budget : ℝ) (D p : ℕ) : Prop :=
  ∀ U : Finset Nat.Primes,(U.card:ℝ)≤budget →
    D≤(joined (S\U) p).card ∧ ((Ico 1 p).image (fun j => j.factorial%p)).card+D≤p-1

theorem enumerated_clipping (S : Finset Nat.Primes) (s p : ℕ) :
    clippedSum s (endpointHistory (enumerate S) p) S.card=∑ i∈S,clipped s (endpoints i.val p).card := by
  have eq := enumerate_window S
  unfold window at eq
  conv_rhs => rw [←eq,sum_image (ordered_injective (enumerate_ordered S) le_rfl)]
  rfl

theorem all_erased_endpoint_bound (S : Finset Nat.Primes) (s : ℕ) :
    ∃ L : ℕ,∀ p>L,p.Prime → ∀ U : Finset Nat.Primes,
      clippedSum s (endpointHistory (enumerate S) p) S.card≤(joined (S\U) p).card+cap s*U.card := by
  obtain ⟨L,exactCount⟩ := all_subfamilies_exact S
  refine ⟨L,fun p hp pp U => ?_⟩
  have split : ∑ i∈S,clipped s (endpoints i.val p).card=
      (∑ i∈S\U,clipped s (endpoints i.val p).card)+∑ i∈S∩U,clipped s (endpoints i.val p).card := by
    conv_lhs => rw [←sdiff_union_inter S U,sum_union (disjoint_sdiff_inter ..)]
  rw [enumerated_clipping,split]
  apply add_le_add
  · rw [exactCount p hp pp _ sdiff_subset,Nat.cast_sum]
    exact sum_le_sum fun _ _ => min_le_left ..
  · have b := sum_le_sum (s:=S∩U) (f:=fun i => clipped s (endpoints i.val p).card)
      (g:=fun _ => cap s) (fun _ _ => min_le_right ..)
    simp only [sum_const,nsmul_eq_mul] at b
    have less : ((S∩U).card:ℝ)≤U.card := by exact_mod_cast card_le_card (inter_subset_right (s₁:=S) (s₂:=U))
    exact b.trans ((mul_le_mul_of_nonneg_right less (by dsimp [cap];positivity)).trans_eq (mul_comm ..))

theorem clipping_implies_survival (S : Finset Nat.Primes) (s : ℕ) :
    ∃ L : ℕ,∀ p>L,p.Prime → ∀ budget b : ℝ,
      b+cap s*budget≤clippedSum s (endpointHistory (enumerate S) p) S.card → survives S budget ⌈b⌉₊ p := by
  obtain ⟨L,le⟩ := all_erased_endpoint_bound S s
  refine ⟨L,fun p hp pp budget b h U size => ?_⟩
  have bnd := le p hp pp U
  have sub := mul_le_mul_of_nonneg_left size (by dsimp [cap];positivity : 0≤cap s)
  have left : ⌈b⌉₊≤(joined (S\U) p).card := Nat.ceil_le.mpr (by linarith)
  exact ⟨left,(Nat.add_le_add_left left _).trans (joined_deficit (S\U) p)⟩

#print axioms enumerated_clipping
#print axioms all_erased_endpoint_bound
#print axioms clipping_implies_survival
end
end Erdos478.TrimmedGaps
