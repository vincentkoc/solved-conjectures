import Green53PairedColumnBalance
import Green53SyndromeHammingBalance

/-! # Sampling a parity fibre by its free coordinates -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset
open Green53AlignedBallPatterns (slab fibre fibre_size mem_slab central slice_section)
open scoped Classical
variable {J V : Type*} [Fintype J] [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  {m : ℕ}

theorem projection_distance (T : Finset J) (x c : J → F) :
    hammingDist x c =
      hammingDist (fun j : {j // j∈T} => x j.val) (fun j => c j.val) +
      hammingDist (fun j : {j // j∉T} => x j.val) (fun j => c j.val) := by
  classical
  rw [show Finset.Subtype.fintype T = Subtype.fintype (fun j : J => j∈T) from Subsingleton.elim ..]
  simpa only [hammingDist,card_filter] using
    (Fintype.sum_subtype_add_sum_subtype (fun j : J => j∈T) (fun j => if x j≠c j then 1 else 0)).symm

/-- A bound on every free-coordinate box transfers with the same density
to the specified fibre. Each pivot costs one unit of signed discrepancy. -/
theorem fibre_sample (Q : (J → F) →ₗ[F] V) (surj : Function.Surjective Q)
    (a : V) (c : Fin m → J → F) (r D : ℕ)
    (control : ∀ T : Finset J, 2^Fintype.card {j // j∉T} ≤
      D*(slab (fun i (j : {j // j∉T}) => c i j.val) r).card) :
    (fibre Q a).card ≤ D*((fibre Q a) ∩ slab c (r+Module.finrank F V)).card := by
  classical
  obtain ⟨z,rfl⟩ := surj a
  obtain ⟨T,piv,sec⟩ := slice_section Q
  change T.card ≤ Module.finrank F V at piv
  let I := {j // j∉T}
  let b (i : Fin m) (j : I) := c i j.val
  choose lift hit keep using sec z
  have inj : Function.Injective lift := by
    intro u v eq; funext j
    exact (keep u j).symm.trans ((congrFun eq j.val).trans (keep v j))
  let G := fibre Q (Q z) ∩ slab c (r+Module.finrank F V)
  have n₀ : Fintype.card I = Fintype.card J - T.card := by
    simpa [I] using (Fintype.card_subtype_compl (fun j : J => j∈T))
  have n₁ := card_le_univ T
  have lands : (slab b r : Set (I → F)).MapsTo lift (G : Set (J → F)) := by
    intro u hu
    refine mem_inter.mpr ⟨(show lift u∈fibre Q (Q z) from mem_filter.mpr ⟨mem_univ _,hit u⟩),?_⟩
    apply (mem_slab ..).2
    intro i
    obtain ⟨lo,hi⟩ := (mem_slab b u).1 hu i
    have add := projection_distance T (lift u) (c i)
    let v := hammingDist (fun j : {j // j∈T} => lift u j.val) (fun j => c i j.val)
    have bound : v≤T.card := by
      have h := hammingDist_le_card_fintype (x:=fun j : {j // j∈T} => lift u j.val) (y:=fun j => c i j.val)
      simpa using h
    have same : (fun j : I => lift u j.val)=u := funext (keep u)
    change hammingDist (lift u) (c i)=v+hammingDist (fun j : I => lift u j.val) (b i) at add
    rw [same] at add
    unfold central
    omega
  have ct := card_le_card_of_injOn lift lands inj.injOn
  have pow : (fibre Q (Q z)).card ≤ 2^Fintype.card I := by
    rw [fibre_size Q surj,n₀]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left piv _)
  exact pow.trans ((control T).trans (Nat.mul_le_mul_left _ ct))
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.projection_distance
#print axioms Green53AlignedGaussianWindows.fibre_sample
