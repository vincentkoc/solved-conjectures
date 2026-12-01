import RudinUnitaryFibers
import RudinPrimitiveRootCounts
import Mathlib.Combinatorics.Pigeonhole

/-! Original progression counts from the size of one unitary divisor and its local root count. -/

set_option pp.fullNames true

open Finset RudinsConjecture.ResidueBounds

namespace RudinsConjecture.Agreement

theorem unitary_count (N m d a h : ℕ) (hh : 0 < h) (hm : 0 < m) (hd : 0 < d)
    (cop : d.Coprime m) (repulse : m*N^(2*h+1) < d^(2*h+1)) :
    Q N (d*m) a ≤ (roots d a).card * (2*h) := by
  classical
  let S := (range N).filter (fun j => IsSquare (d*m*j+a))
  let r := fun j => (d*m*j+a).sqrt
  have rep {j} (hj : j∈S) : (r j)^2 = d*m*j+a := by
    obtain ⟨z,hz⟩ := (mem_filter.mp hj).2
    simp [r,hz,sq]
  have inside (j) (hj : j∈S) : r j % d ∈ roots d a := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),?_⟩
    calc
      (r j%d)^2 ≡ (r j)^2 [MOD d] := (Nat.mod_modEq _ _).pow _
      _ ≡ a [MOD d] := by
        rw [rep hj]
        exact Nat.modEq_iff_dvd.mpr (by push_cast; exact ⟨-(m:ℤ)*j,by ring⟩)
  have original : Q N (d*m) a = S.card := by
    rw [←Set.ncard_coe_finset S]
    apply congrArg Set.ncard
    ext j
    simp [S]
  rw [original]
  by_contra! many
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to inside many
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq hb
  let j := T.orderEmbOfFin card
  have good (i) := mem_filter.mp (sub (T.orderEmbOfFin_mem card i))
  have hS (i) : j i ∈ S := (good i).1
  have key (i) : r (j i) % d = b := (good i).2
  have inject : Function.Injective (fun i => r (j i)) := by
    intro i k he
    apply j.injective
    have eqn := congrArg (fun x : ℕ => x^2) he
    change (r (j i))^2=(r (j k))^2 at eqn
    rw [rep (hS i),rep (hS k)] at eqn
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hm) (Nat.add_right_cancel eqn)
  exact (Nat.not_le_of_lt repulse) (unitary_fiber_power h m d N a hh hm hd cop _ inject
    (fun i => ⟨j i,mem_range.mp (mem_filter.mp (hS i)).1,rep (hS i)⟩)
    (fun i => (key i).trans (key 0).symm))

theorem unitary_count_of_power (N m d a h : ℕ) (hh : 0 < h) (hm : 0 < m) (hd : 0 < d)
    (cop : d.Coprime m) (hn : 0 < N) (hsize : N^2 ≤ d) (small : m < N^(2*h+1)) :
    Q N (d*m) a ≤ (roots d a).card*(2*h) := by
  apply unitary_count N m d a h hh hm hd cop
  calc
    _ < N^(2*h+1)*N^(2*h+1) := Nat.mul_lt_mul_of_pos_right small (pow_pos hn _)
    _ = (N^2)^(2*h+1) := by rw [sq,mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left hsize _

end RudinsConjecture.Agreement

#print axioms RudinsConjecture.Agreement.unitary_count
#print axioms RudinsConjecture.Agreement.unitary_count_of_power
