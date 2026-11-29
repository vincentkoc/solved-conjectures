import CunninghamJonesWeightedRoot

/-! Integral resultants turn the auxiliary root bound into a factor bound. -/
namespace CunninghamChain.JonesAuxiliary
open Polynomial
open scoped Polynomial

private theorem resultant_norm {A Q : ℤ[X]} (ha : A.Monic)
    (h : ∀ z ∈ (A.map (Int.castRingHom ℂ)).roots, (Q.map (Int.castRingHom ℂ)).eval z ≠ 0) :
    1 ≤ ‖((A.map (Int.castRingHom ℂ)).roots.map (Q.map (Int.castRingHom ℂ)).eval).prod‖ := by
  let f := Int.castRingHom ℂ
  let G := A.map f
  let B := Q.map f
  let N := A.resultant Q A.natDegree Q.natDegree
  have he : f N = (G.roots.map B.eval).prod := by
    have e := resultant_eq_prod_eval G B Q.natDegree (natDegree_map_le ..) (IsAlgClosed.splits G)
    rw [(ha.map f).leadingCoeff,one_pow,one_mul] at e
    simpa only [G,B,ha.natDegree_map,resultant_map_map,N] using e
  have hp : (G.roots.map B.eval).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hm
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp hm
    exact h z hz he
  have hn : N ≠ 0 := by
    intro hN
    exact hp (he.symm.trans (by rw [hN,map_zero]))
  change 1 ≤ ‖(G.roots.map B.eval).prod‖
  rw [←he,show f N = (N:ℂ) from rfl,Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs]
  exact_mod_cast (show 1 ≤ N.natAbs from Int.natAbs_pos.mpr hn)

private theorem aggregate (s : Multiset ℂ) (B : ℂ → ℂ) (M : ℝ) (j : ℕ) (hm : 0 ≤ M)
    (h : ∀ z ∈ s, (‖z‖^(j+1))^12 * ‖B z‖ ≤ M * ‖z‖^79) :
    (‖s.prod‖^(j+1))^12 * ‖(s.map B).prod‖ ≤ M^s.card * ‖s.prod‖^79 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have lo := h z (Multiset.mem_cons_self ..)
    have hi := ih (fun a ha => h a (Multiset.mem_cons_of_mem ha))
    simpa only [Multiset.map_cons,Multiset.card_cons,Multiset.prod_cons,norm_mul,mul_pow,
      pow_succ _ s.card,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul lo hi (by positivity) (by positivity)

theorem weighted_factor {m j : ℕ} (hm : 14 ≤ m) {A : ℤ[X]} (ha : A.Monic)
    (dv : A ∣ jonesSumPolynomial m j) :
    ((A.coeff 0).natAbs^(j+1))^12 ≤ (72*m^12)^A.natDegree * (A.coeff 0).natAbs^79 := by
  let f := Int.castRingHom ℂ
  let G := A.map f
  let B := (auxiliary.map f).eval
  have hd : G.roots.card=A.natDegree := (IsAlgClosed.splits G).natDegree_eq_card_roots.symm.trans
    (ha.natDegree_map _)
  have root (z : ℂ) (hz : z ∈ G.roots) :
      ((jonesSumPolynomial m j).map f).IsRoot z :=
    (isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd f dv)
  have lo : 1 ≤ ‖(G.roots.map B).prod‖ := resultant_norm ha (fun z hz =>
    auxiliary_eval_ne_zero (jones_root_distance (by omega) (root z hz)).1)
  have hi := aggregate G.roots B (72*(m:ℝ)^12) j (by positivity) (fun z hz =>
    weighted_root hm (root z hz))
  have H := (le_mul_of_one_le_right (show 0 ≤ (‖G.roots.prod‖^(j+1))^12 by positivity) lo).trans hi
  have co := congrArg norm ((IsAlgClosed.splits G).coeff_zero_eq_prod_roots_of_monic (ha.map f))
  simp at co
  rw [hd,←co,show G.coeff 0=f (A.coeff 0) from coeff_map ..] at H
  apply Nat.cast_le (α:=ℝ) |>.mp
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs,
    f,Int.coe_castRingHom,Complex.norm_intCast] using H

#print axioms weighted_factor
end CunninghamChain.JonesAuxiliary
