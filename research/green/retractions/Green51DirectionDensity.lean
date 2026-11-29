import Green51Hyperplane
import Green51DirectionRetraction
import Green51CircuitBall

/-! # Pulling prescribed omissions back through a linear map -/

namespace Green51DirectionDensity
open Finset Green53ParityThreshold
open scoped Classical Pointwise
variable {G H : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Module F H] [Fintype H] [DecidableEq H]

/-- Some translate of a linear preimage has at least the target density and preserves
all prescribed omissions, even if the map has proper image. -/
theorem pullback (D : Finset G) (B : Finset H) (L : G →ₗ[F] H)
    (avoid : ∀ d ∈ D, L d ∉ B+B) :
    ∃ A : Finset G, (∀ d ∈ D, d ∉ A+A) ∧ B.card*Fintype.card G ≤ A.card*Fintype.card H := by
  let row (t : H) := univ.filter (fun x : G => t + L x ∈ B)
  have sums : (∑ t, (row t).card) = Fintype.card G * B.card := by
    simp only [row,card_filter]
    rw [sum_comm]
    have translate (x : G) : (∑ t : H, if t+L x∈B then 1 else 0) = B.card := by
      calc
        _ = ∑ t : H, if t∈B then 1 else 0 := Equiv.sum_comp (Equiv.addRight (L x)) _
        _ = B.card := by simp
    simp [translate]
  have ex : ∃ t : H, B.card * Fintype.card G ≤ (row t).card * Fintype.card H := by
    by_contra! h
    have bad := sum_lt_sum_of_nonempty (s:=(univ : Finset H)) univ_nonempty (fun t _ => h t)
    rw [←sum_mul,sums] at bad
    simp only [sum_const,card_univ,nsmul_eq_mul] at bad
    nlinarith
  obtain ⟨t,ht⟩ := ex
  refine ⟨row t,?_,ht⟩
  intro d hd rep
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp rep
  apply avoid _ hd
  have val : (t+L x)+(t+L y) = L (x+y) := by
    rw [map_add,add_add_add_comm,ZModModule.add_self,zero_add]
  exact val ▸ add_mem_add (mem_filter.mp hx).2 (mem_filter.mp hy).2

end Green51DirectionDensity

namespace Green51DirectionDensity
open Finset Green53ParityThreshold Green51Hyperplane Green51GirthFrame Green51ShortRelationCode
open Green51DirectionRetraction Green51CircuitBall
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- A single odd circuit already bounds the size of any set whose double misses it. -/
theorem circuit_upper {D C A : Finset G} {k : ℕ} (hC : ShortestOddCircuit D C)
    (size : C.card = 2*k+1) (avoid : ∀ c ∈ C, c ∉ A+A) :
    2*A.card * 2^(2*k) + Fintype.card G * (2*k).choose k ≤ Fintype.card G * 2^(2*k) := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<C.card by omega)
  let B := C.erase p
  have sz : B.card = 2*k := by rw [show B=C.erase p from rfl,card_erase_of_mem hp,size];omega
  let e : Fin (2*k) ≃ ↥B := Fintype.equivOfCardEq (by simpa using sz.symm)
  let v (i : Fin (2*k)) : G := (e i).val
  have sum : (∑ i, v i) = p := by
    calc
      _ = ∑ x : B, (x:G) := Equiv.sum_comp e _
      _ = ∑ x ∈ B, x := sum_coe_sort B (fun x : G => x)
      _ = p := by
        have h := C.sum_erase_add id hp
        change (∑ x ∈ B, x) + p = ∑ x ∈ C, x at h
        rw [hC.2.2.1] at h
        exact (eq_neg_of_add_eq_zero_left h).trans (neg_eq_of_add_eq_zero_left (ZModModule.add_self _))
  exact folded_pullback A k v (fun i => avoid _ (erase_subset _ _ (e i).property)) (sum ▸ avoid p hp)

/-- At most three excess directions suffice for the central-binomial bound to be exact.
The rank is intrinsic to the direction set and the ambient dimension is arbitrary. -/
theorem extremal_card {D C : Finset G} {k : ℕ} (hC : ShortestOddCircuit D C)
    (size : C.card = 2*k+1) (rank : D.card ≤ Module.finrank F (Submodule.span F (D:Set G)) + 3) :
    ∃ A : Finset G, (∀ d ∈ D, d ∉ A+A) ∧
      2*A.card * 2^(2*k) + Fintype.card G * (2*k).choose k = Fintype.card G * 2^(2*k) ∧
      ∀ B : Finset G, (∀ d ∈ D, d ∉ B+B) → B.card ≤ A.card := by
  obtain ⟨L,_,maps⟩ := fold hC (at_most_eight D rank)
  obtain ⟨T,hit⟩ := circuit_to_ball hC size
  obtain ⟨A,avoid,large⟩ := pullback D (ball k 0) (T.comp L) (fun d hd => hit _ (maps d hd))
  simp only [Fintype.card_fun,Fintype.card_fin,F,ZMod.card,Nat.add_zero] at large
  have model : 2*(ball k 0).card+(2*k).choose k=2^(2*k) := by simpa using (hamming_ball_data k 0).1
  have upper := circuit_upper hC size (fun c h => avoid c (hC.1 h))
  have lo := Nat.mul_le_mul_left 2 large
  have eq : 2*A.card * 2^(2*k) + Fintype.card G * (2*k).choose k = Fintype.card G * 2^(2*k) := by
    nlinarith only [upper,lo,congrArg (fun n => Fintype.card G*n) model]
  refine ⟨A,avoid,eq,?_⟩
  intro B hb
  have b := circuit_upper hC size (fun c h => hb c (hC.1 h))
  rw [←eq] at b
  have le : (2*B.card) * 2^(2*k) ≤ (2*A.card) * 2^(2*k) := Nat.le_of_add_le_add_right b
  have := Nat.le_of_mul_le_mul_right le (show 0 < 2^(2*k) by positivity)
  omega

end Green51DirectionDensity

#print axioms Green51DirectionDensity.pullback
#print axioms Green51DirectionDensity.circuit_upper
#print axioms Green51DirectionDensity.extremal_card
