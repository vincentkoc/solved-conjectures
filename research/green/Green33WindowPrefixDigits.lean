import Mathlib

/-! Initial digit blocks for a direct sum that only covers a prefix.
The two summand sets can have arbitrary elements beyond that prefix. -/
namespace Green33WindowTiles
open Set

/-- Covers the prescribed prefix and has unique ordered addition on the
entire product. There is no support condition at the upper boundary. -/
def Prefix (X Y : Set ℕ) (L : ℕ) : Prop :=
  (∀ n<L, ∃ x∈X, ∃ y∈Y, x+y=n) ∧
  ∀ x∈X, ∀ y∈Y, ∀ u∈X, ∀ v∈Y, x+y=u+v → y=v

private theorem remove_block {g k t a r : ℕ} (short : r<g) (sum : a+t*g=k*g+r) :
    t≤k ∧ a=(k-t)*g+r := by
  have tk : t≤k := by
    by_contra! h
    have := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
    nlinarith
  refine ⟨tk,?_⟩
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right g tk
  omega

/-- Until the first nonmultiple in Y, membership of X is constant on each
block, up to the cutoff. This includes a truncated last block. -/
theorem constant_before {X Y : Set ℕ} {L g D : ℕ} (tile : Prefix X Y L) (y0 : 0∈Y)
    (mult : ∀ y∈Y, y<D → g∣y) (k r : ℕ) (small : r<g) (room : k*g+r<L) (cut : k*g+r<D) :
    k*g∈X ↔ k*g+r∈X := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    constructor
    · intro base
      obtain ⟨a,ha,b,hb,eq⟩ := tile.1 _ room
      by_cases bz : b=0
      · have id : a=k*g+r := by omega
        exact id ▸ ha
      · obtain ⟨t,et⟩ := mult b hb (by omega)
        rw [Nat.mul_comm] at et
        have split := remove_block small (by simpa only [←et] using eq : a+t*g=k*g+r)
        have tp : 0<t := by
          apply Nat.pos_of_ne_zero
          rintro rfl
          exact bz (by simpa using et)
        have lower : (k-t)*g+r∈X := split.2 ▸ ha
        have prev := (ih (k-t) (by omega) (by nlinarith [split.2] : (k-t)*g+r<L)
          (by nlinarith [split.2] : (k-t)*g+r<D)).mpr lower
        exact (bz (tile.2 _ prev _ hb _ base 0 y0 (by omega))).elim
    · intro atEnd
      obtain ⟨a,ha,b,hb,eq⟩ := tile.1 (k*g) (by omega)
      by_cases bz : b=0
      · have id : a=k*g := by omega
        rwa [←id]
      · obtain ⟨t,et⟩ := mult b hb (by omega)
        rw [Nat.mul_comm] at et
        have split := remove_block (show 0<g by omega) (by simpa only [←et,Nat.add_zero] using eq : a+t*g=k*g+0)
        have id : a=(k-t)*g := by simpa using split.2
        have tp : 0<t := by
          apply Nat.pos_of_ne_zero
          rintro rfl
          exact bz (by simpa using et)
        have prev := (ih (k-t) (by omega) (by omega : (k-t)*g+r<L)
          (by omega : (k-t)*g+r<D)).mp (id ▸ ha)
        exact (bz (tile.2 _ prev _ hb _ atEnd 0 y0 (by omega))).elim

private theorem removeAux {g k a t : ℕ} (_ : 0<g) (eq : a+t*g=k*g) :
    a=(k-t)*g := by
  rw [Nat.sub_mul]
  omega

/-- The other factor uses only multiples of the first positive digit g once
the initial block [0,g) occurs in X. -/
theorem multiples_before {X Y : Set ℕ} {L g : ℕ} (tile : Prefix X Y L)
    (x0 : 0∈X) (y0 : 0∈Y) (gp : 0<g) (yg : g∈Y) (initial : ∀ i<g,i∈X) :
    ∀ y∈Y, y<L → g∣y := by
  classical
  by_contra! bad
  let m := Nat.find bad
  have ym : m∈Y := (Nat.find_spec bad).1
  have ml : m<L := (Nat.find_spec bad).2.1
  have non : ¬g∣m := (Nat.find_spec bad).2.2
  have earlier (b : ℕ) (hb : b∈Y) (bm : b < m) : g∣b := by
    by_contra fail
    exact Nat.find_min bad bm ⟨hb,by omega,fail⟩
  let k := m/g
  let r := m%g
  have digit : k*g+r=m := by simpa [k,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div m g
  have small : r<g := Nat.mod_lt _ gp
  have rp : 0<r := Nat.pos_of_ne_zero (fun hz => non (Nat.dvd_of_mod_eq_zero hz))
  obtain ⟨a,ha,b,hb,sum⟩ := tile.1 (k*g) (by omega)
  by_cases bz : b=0
  · have id : a=k*g := by omega
    have eq : g=m := tile.2 _ ha _ yg (g-r) (initial _ (by omega)) _ ym (by omega)
    exact non (eq ▸ dvd_refl g)
  · obtain ⟨t,et⟩ := earlier b hb (by omega)
    rw [Nat.mul_comm] at et
    have sp := removeAux (g:=g) (k:=k) (a:=a) (t:=t) gp (by simpa only [←et] using sum)
    have den : (k-t)*g+r < m := by omega
    have shifted := (constant_before tile y0 earlier (k-t) r small (by omega) den).mp (sp ▸ ha)
    have eq : b=m := tile.2 _ shifted b hb 0 x0 m ym (by omega)
    omega

/-- If the other factor has no unit difference, every occupied site of X
with at least one more covered prefix position has a neighbour in X. -/
theorem adjacency_before {X Y : Set ℕ} {L : ℕ} (tile : Prefix X Y L)
    (x0 : 0∈X) (y0 : 0∈Y) (avoid : ∀ y∈Y, y+1∉Y) (x : ℕ) (hx : x∈X) (room : x+1<L) :
    x+1∈X ∨ ∃ u∈X,u+1=x := by
  classical
  by_cases pos : ∃ y, 0<y ∧ y∈Y ∧ y<L
  · let g := Nat.find pos
    have gp : 0<g := (Nat.find_spec pos).1
    have gy : g∈Y := (Nat.find_spec pos).2.1
    have gl : g<L := (Nat.find_spec pos).2.2
    have g2 : 1<g := by
      by_contra! bad
      have eq : g=1 := by omega
      exact avoid 0 y0 (by simpa [eq] using gy)
    have initial (i : ℕ) (hi : i<g) : i∈X := by
      obtain ⟨a,ha,b,hb,eq⟩ := tile.1 i (by omega)
      have bz : b=0 := by
        by_contra z
        exact Nat.find_min pos (show b<g by omega) ⟨Nat.pos_of_ne_zero z,hb,by omega⟩
      exact (show a=i by omega) ▸ ha
    have mult := multiples_before tile x0 y0 gp gy initial
    let k := x/g
    let r := x%g
    have digit : k*g+r=x := by simpa [k,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div x g
    have small : r<g := Nat.mod_lt _ gp
    have atBase := (constant_before tile y0 mult k r small (by omega) (by omega)).mpr (digit.symm ▸ hx)
    by_cases rz : r=0
    · have step := (constant_before tile y0 mult k 1 g2 (by omega) (by omega)).mp atBase
      exact Or.inl ((show k*g+1=x+1 by omega) ▸ step)
    · exact Or.inr ⟨k*g+(r-1),(constant_before tile y0 mult k (r-1) (by omega) (by omega) (by omega)).mp atBase,by omega⟩
  · obtain ⟨a,ha,b,hb,eq⟩ := tile.1 (x+1) room
    have bz : b=0 := by by_contra z;exact pos ⟨b,Nat.pos_of_ne_zero z,hb,by omega⟩
    exact Or.inl ((show a=x+1 by omega) ▸ ha)

#print axioms Prefix
#print axioms constant_before
#print axioms multiples_before
#print axioms adjacency_before
end Green33WindowTiles
