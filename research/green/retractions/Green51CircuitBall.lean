import Green51ThresholdExample
import Green51OddCircuitBasis

/-! # Mapping an arbitrary odd circuit to the omitted Hamming layers -/

namespace Green51CircuitBall
open Finset Green53ParityThreshold Green51Hyperplane Green51GirthFrame Green51NearThreshold
open scoped Classical Pointwise
abbrev Cube (k : ℕ) := Fin (2*k) → F

def top (k : ℕ) : Cube k := fun _ => 1
def almost {k : ℕ} (i : Fin (2*k)) : Cube k := top k + Pi.single i 1

theorem total (k : ℕ) : (∑ i : Fin (2*k), almost i) = top k := by
  ext j
  simp [almost,top,Finset.sum_apply,Pi.single_apply,sum_add_distrib,nsmul_eq_mul,show (2:F)=0 by decide]

theorem top_missing (k : ℕ) : top k ∉ ball k 0 + ball k 0 := by
  rw [ball_sum_iff]
  have e : (splitSupport (2*k) 0 (top k)).1 = univ := by
    ext j
    change (j ∈ univ.filter (fun a => top k (Fin.castAdd 0 a) ≠ 0)) ↔ _
    simp [top]
  simp [e]

theorem almost_missing {k : ℕ} (i : Fin (2*k)) : almost i ∉ ball k 0 + ball k 0 := by
  rw [ball_sum_iff]
  have e : (splitSupport (2*k) 0 (almost i)).1 = univ.erase i := by
    ext j
    change (j ∈ univ.filter (fun a => almost i (Fin.castAdd 0 a) ≠ 0)) ↔ _
    by_cases h : j = i
    · subst j
      simp [almost,top,Pi.single_apply,ZModModule.add_self]
    · simp [almost,top,Pi.single_apply,h]
  rw [e,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  have := i.isLt
  omega

variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- All points of a shortest odd circuit map into the two missing layers of one ball. -/
theorem circuit_to_ball {D C : Finset G} {k : ℕ} (hC : ShortestOddCircuit D C)
    (size : C.card = 2*k+1) :
    ∃ L : G →ₗ[F] Cube k, ∀ c ∈ C, L c ∉ ball k 0 + ball k 0 := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < C.card by omega)
  let B := C.erase p
  have sz : B.card = 2*k := by rw [show B=C.erase p from rfl,card_erase_of_mem hp,size];omega
  let e : ↥B ≃ Fin (2*k) := Fintype.equivOfCardEq (by simpa using sz)
  let w (x : G) : Cube k := if hx : x ∈ B then almost (e ⟨x,hx⟩) else top k
  obtain ⟨L,hw⟩ := extend_values (independent_erase hC hp) w
  have eq (x : B) : L x = almost (e x) := (hw _ x.property).trans (dif_pos x.property)
  have rest : (∑ x ∈ B, L x) = top k := by
    rw [←sum_coe_sort B (fun x : G => L x)]
    simp_rw [eq]
    exact (Equiv.sum_comp e (fun j => almost j)).trans (total k)
  have zp : L p = top k := by
    have sum := congrArg L (C.add_sum_erase id hp)
    change L (p + ∑ x ∈ B, x) = L (∑ x ∈ C, x) at sum
    rw [map_add,map_sum,hC.2.2.1,map_zero,rest] at sum
    exact eq_neg_of_add_eq_zero_left sum |>.trans (neg_eq_of_add_eq_zero_left (ZModModule.add_self _))
  refine ⟨L,fun c hc => ?_⟩
  by_cases same : c = p
  · rw [same,zp]
    exact top_missing k
  · have h : c ∈ B := mem_erase.mpr ⟨same,hc⟩
    rw [eq ⟨c,h⟩]
    exact almost_missing _

end Green51CircuitBall

#print axioms Green51CircuitBall.Cube
#print axioms Green51CircuitBall.top
#print axioms Green51CircuitBall.almost
#print axioms Green51CircuitBall.total
#print axioms Green51CircuitBall.top_missing
#print axioms Green51CircuitBall.almost_missing
#print axioms Green51CircuitBall.circuit_to_ball
