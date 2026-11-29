import HosoyaTwoDiagonalAffineGCD

/-! Clear a list of numerator factors using the fixed pairwise gcd bounds
for distinct affine sites on the two diagonals. -/
namespace Arxiv.«2211.10788».HosoyaQuotients
open HosoyaAffineAlgebra

def values (T : List AffineSite) (t : ℕ) := (T.map fun u => u.value t).prod

def shifted (u : AffineSite) (j : ℕ) : AffineSite := ⟨u.side,u.offset+u.step*j,u.step⟩

theorem shifted_value (u : AffineSite) (j t : ℕ) : (shifted u j).value t=u.value (t+j) := by
  simp only [shifted,AffineSite.value];congr 1;ring

theorem shift_injective (j : ℕ) : Function.Injective (fun u => shifted u j) := by
  rintro ⟨s,r,d⟩ ⟨v,c,f⟩ h
  simp [shifted] at h
  obtain ⟨rfl,h,rfl⟩ := h
  congr 1;omega

theorem shift_separates {u v : AffineSite} {i j : ℕ} (iu : 0<u.step) (off : v.offset≤u.offset)
    (ij : i<j) : shifted u j≠shifted v i := by
  intro eq
  have step := congrArg AffineSite.step eq
  change u.step=v.step at step
  have same : u.offset+u.step*j=v.offset+v.step*i := congrArg AffineSite.offset eq
  rw [←step] at same
  have := Nat.mul_lt_mul_of_pos_left ij iu
  omega

theorem values_pos (T : List AffineSite) (t : ℕ) : 0<values T t := by
  induction T with
  | nil => simp [values]
  | cons u T ih =>
    change 0<u.value t*values T t
    apply Nat.mul_pos _ ih
    cases e : u.side <;> simp only [AffineSite.value,e,HosoyaNeighbor.value,lucasFibonacciSum,lowerNeighborAtAddTwo]
    all_goals have := Nat.fib_pos.mpr (show 0<u.offset+u.step*t+2 by omega)
    all_goals try have := Nat.fib_pos.mpr (show 0<u.offset+u.step*t+2+2 by omega)
    all_goals omega

theorem factor_dvd_values {u : AffineSite} {T : List AffineSite} (mem : u∈T) (t : ℕ) :
    u.value t∣values T t := List.dvd_prod (List.mem_map.mpr ⟨u,mem,rfl⟩)

def clearance (u : AffineSite) (T : List AffineSite) := (T.map (pairBound u)).prod

theorem clearance_pos (u : AffineSite) {T : List AffineSite} (up : 0<u.step)
    (ok : ∀ v∈T,0<v.step ∧ u≠v) : 0<clearance u T := by
  induction T with
  | nil => simp [clearance]
  | cons v T ih =>
    have a := ok v (by simp)
    exact Nat.mul_pos (pair_bound_pos up a.1 a.2) (ih (fun x hx => ok x (by simp [hx])))

theorem gcd_values_clearance (u : AffineSite) (T : List AffineSite) (t : ℕ) :
    (u.value t).gcd (values T t) ∣ clearance u T := by
  induction T with
  | nil => simp [values,clearance]
  | cons v T ih =>
    exact (gcd_mul_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul (gcd_divides_pair_bound u v t) ih)

theorem clear_values (u : AffineSite) (T : List AffineSite) (t c : ℕ)
    (h : u.value t ∣ c*values T t) : u.value t ∣ c*clearance u T := by
  have a : u.value t ∣ (u.value t).gcd c*(u.value t).gcd (values T t) := by
    have hh := gcd_mul_dvd_mul_gcd (u.value t) c (values T t)
    simpa only [gcd_eq_nat_gcd,Nat.gcd_eq_left h] using hh
  exact a.trans (Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (gcd_values_clearance u T t))

#print axioms clear_values
end Arxiv.«2211.10788».HosoyaQuotients
