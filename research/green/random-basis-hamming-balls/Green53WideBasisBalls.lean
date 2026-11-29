import Green53PhysicalHammingRows
import Green53PinnedDirectionAvoidance
import Green53HammingBinomialGap

/-! # An uncovered translate of each prescribed direction for Hamming balls in different bases -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

local notation "F" => ZMod 2

theorem wide_balls {n K : ℕ} (bases : Fin K → Cube n ≃ₗ[F] Cube n)
    (P : Finset (Fin n)) (t R : ℕ)
    (indep : independent_readings (readings bases) (K*P.card+t)) :
    ∃ W : Submodule F (Cube n), Module.finrank F W + K*P.card = n ∧
    ∀ H : Submodule F (Cube n), H ≤ W →
      K * Nat.card H * (n-P.card).choose t < 2^t * (n-R).choose t →
      ∀ centres : Fin K → Cube n, ∃ x : Cube n,
        ∀ h ∈ H, ∀ i, R < hammingDist (bases i (x+h)) (bases i (centres i)) := by
  classical
  let a := readings bases
  let S : Finset (Fin K × Fin n) := pins P
  let W := (coordinate_map a S).ker
  have size : S.card = K*P.card := by simp [S,pins]
  have ind : independent_readings a (S.card+t) := by simpa [size,a] using indep
  have rank := rank_budget a S (ind S (by omega))
  refine ⟨W,?_,?_⟩
  · change Module.finrank F (coordinate_map a S).ker + K*P.card = n
    omega
  intro H dir budget centres
  let c (z : Fin K × Fin n) := bases z.1 (centres z.1) z.2
  let u (z : Fin K × Fin n) := c z+1
  have len (i : Fin K) : (unpinned P i).card = n-P.card := by simp [unpinned,Finset.card_compl]
  obtain ⟨x,hx,hfew⟩ := prescribed_directions a S (unpinned P) u c (n-R) t (n-P.card)
    (separate_rows P) len ind H dir budget
  refine ⟨x,?_⟩
  intro h hh i
  have stay : x+h ∈ cylinder a S u := by
    simp only [cylinder,mem_filter,mem_univ,true_and] at hx ⊢
    intro j hj
    have zero : a j h = 0 := congrFun (LinearMap.mem_ker.mp (dir hh)) ⟨j,hj⟩
    rw [map_add,zero,add_zero,hx j hj]
  have total := outside_count bases P (fun i => bases i (centres i)) (x+h) stay i
  have tail := hfew h hh i
  change (agreeing_bits (readings bases) (unpinned P i) (fun z => bases z.1 (centres z.1) z.2) (x+h)).card < n-R at tail
  omega

end Green53BasisHoles

#print axioms Green53BasisHoles.wide_balls
