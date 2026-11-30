import Erdos722SharpMarkedLoads
import Erdos722CriticalDirectionCharges

/-! Each positive intersection of two distinct blocks saves a further power of
the order, even at a specified source or target point. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv CriticalDirections HigherRegularPacking
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

def remainderWeight (r : ℕ) : ℕ := (6*2^(2*r))*binomialFactor (4*r)

theorem orbitSize_covers_union {v k t : ℕ} (le : t≤k) :
    v.choose (2*k-t)≤orbitSize v k k t := by
  let d := 2*k-t
  have kd : k≤d := by dsimp [d];omega
  have diff : d-k=k-t := by dsimp [d];omega
  have eq := Nat.choose_mul (n:=v) (k:=d) (s:=k) kd
  rw [diff] at eq
  change v.choose d≤_
  calc
    _ ≤ v.choose d*d.choose k := Nat.le_mul_of_pos_right _ (Nat.choose_pos kd)
    _ = v.choose k*(v-k).choose (k-t) := eq
    _ ≤ v.choose k*((v-k).choose (k-t)*k.choose t) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.choose_pos le))
    _ = _ := by simp [orbitSize,Nat.mul_comm]

theorem middle_masses {r t : ℕ} (hr : 2≤r) (ht : 0<t) (tr : t<r)
    (large : 8*r≤Fintype.card X) (room : 3*binomialFactor (4*r)≤Fintype.card X)
    (D : Finset (Finset X)) (u : ∀ A∈D,A.card=2*r)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (s : Perm X) (free : ∀ y,s y≠y) (x : X) :
    let v := Fintype.card X
    let k := 2*r
    let P := pairs D D t
    let Q := targetPairs s k t
    mass v k t (through P x).card Q.card≤(remainderWeight r:ℝ)/v ∧
      mass v k t P.card (through Q x).card≤(remainderWeight r:ℝ)/v := by
  let v := Fintype.card X
  let k := 2*r
  let d := 2*k-t
  let P := pairs D D t
  let Q := targetPairs s k t
  have rk : r≤k := by dsimp [k];omega
  have three : 3≤k := by dsimp [k];omega
  have hd : d≤4*r := by dsimp [d,k];omega
  have dp : 1≤d := by dsimp [d,k];omega
  have h := middle_neighbours (t:=t) rk D u thin
  have p : P.card≤v^r*(2^k*v^(r-t)) := (pair_count h).trans (Nat.mul_le_mul_right _ (packing_card u thin rk))
  have pp : (through P x).card≤2*v^(r-1)*(2^k*v^(r-t)) := by
    apply (pair_point_count x h).trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (packing_point_card u thin rk (by omega) x))
  have q : Q.card≤v^(k-1) := by
    calc
      _ ≤ v*(v-2).choose (k-2) := (target_count ..).trans (overlap_class_positive_bound s free (by omega) ht)
      _ ≤ v*v^(k-2) := Nat.mul_le_mul_left _ ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))
      _ = _ := by rw [←pow_succ',show k-2+1=k-1 by omega]
  have qp : (through Q x).card≤6*v^(k-2) := (target_point ..).trans ((Nat.add_le_add
      (adjacent_seed_point three ht s free x) (adjacent_seed_point three ht s free (s.symm x))).trans_eq (by ring))
  let M := 6*2^k
  have enough (a b : ℕ) (h : v*a*b≤M*v^(d-1)) : mass v k t a b≤(remainderWeight r:ℝ)/v := by
    have dn : 0<v.choose d := Nat.choose_pos (by dsimp [v];omega)
    have dom : v.choose d≤orbitSize v k k t := orbitSize_covers_union (by omega)
    have bound := row_product_weight (a:=v*a) (b:=b) hd dp
      (by dsimp [v];omega : 2*(4*r)≤v) room h
    change (v:ℝ)*a*b/(orbitSize v k k t:ℝ)≤_
    apply le_trans (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast dn : (0:ℝ)<v.choose d)
      (by exact_mod_cast dom : (v.choose d:ℝ)≤orbitSize v k k t)) _
    simpa only [remainderWeight,M,k,Nat.cast_mul,div_eq_mul_inv,mul_assoc] using bound
  constructor
  · apply enough
    calc
      _ ≤ v*(2*v^(r-1)*(2^k*v^(r-t)))*v^(k-1) := Nat.mul_le_mul (Nat.mul_le_mul_left v pp) q
      _ = (2*2^k)*v^((r-1)+(r-t)+(k-1)+1) := by simp only [pow_add,pow_one];ring
      _ ≤ M*v^(d-1) := by
        rw [show (r-1)+(r-t)+(k-1)+1=d-1 by dsimp [d,k];omega]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2≤6))
  · apply enough
    calc
      _ ≤ v*(v^r*(2^k*v^(r-t)))*(6*v^(k-2)) := Nat.mul_le_mul (Nat.mul_le_mul_left v p) qp
      _ = M*v^(r+(r-t)+(k-2)+1) := by dsimp [M];simp only [pow_add,pow_one];ring
      _ = M*v^(d-1) := by rw [show r+(r-t)+(k-2)+1=d-1 by dsimp [d,k];omega]

#print axioms orbitSize_covers_union
#print axioms middle_masses
end
end Erdos722.CriticalOrbitPacking
