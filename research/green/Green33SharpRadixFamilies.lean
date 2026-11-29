import Green33StrictInitialInterval

/-! Consecutive long sites with disjoint radix-two blocks attain the residual
cost bound exactly for infinitely many different seed sizes. -/
open Finset
namespace Green33WeightedFrontier
open Green33ApproximateCovers

def sharpOrder (n : ℕ) : ℕ+ := ⟨2*(n+2)^2+(2*n+1),by positivity⟩
def sharpLong (n : ℕ) := natBlock (sharpOrder n) 0 (n+2)
def sharpShort (n : ℕ) : Finset (ZMod (sharpOrder n)) :=
  (range (2*(n+2))).image (fun j => ((2*n+2+j*(n+2):ℕ):ZMod (sharpOrder n)))

private theorem room (n : ℕ) : 2*n+2≤(sharpOrder n).val := by
  change 2*n+2≤2*(n+2)^2+(2*n+1)
  nlinarith

theorem sharp_short_card (n : ℕ) : (sharpShort n).card=2*(n+2) := by
  unfold sharpShort
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  have valid (v : ℕ) (hv : v∈range (2*(n+2))) : 2*n+2+v*(n+2)<(sharpOrder n).val := by
    have cap := Nat.mul_le_mul_right (n+2) (Nat.succ_le_of_lt (mem_range.mp hv))
    change _<2*(n+2)^2+(2*n+1)
    nlinarith only [cap,Nat.zero_le n]
  have same := congrArg ZMod.val eq
  change (((2*n+2+i*(n+2):ℕ):ZMod (sharpOrder n)).val)=(((2*n+2+j*(n+2):ℕ):ZMod (sharpOrder n)).val) at same
  rw [ZMod.val_natCast_of_lt (valid _ hi),ZMod.val_natCast_of_lt (valid _ hj)] at same
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<n+2) (by omega)

theorem sharp_repairs (n : ℕ) (z : ZMod (sharpOrder n)) (hole : z∉strictSums (sharpLong n)) :
    ∃ a∈sharpLong n, ∃ u∈sharpShort n, a+u=z := by
  let m := n+2
  let ℓ := 2*n+1
  let t := (z-1).val
  have lift : (t:ZMod (sharpOrder n))+1=z := by simp [t]
  have low : ℓ≤t := by
    by_contra! small
    apply hole
    rw [sharpLong,strict_initial n (room n)]
    exact mem_image.mpr ⟨t,mem_range.mpr small,by simpa [Nat.cast_add,add_comm] using lift⟩
  let v := t-ℓ
  have maxT : t<(sharpOrder n).val := (z-1).val_lt
  change t<2*m^2+ℓ at maxT
  have bounded : v<2*m*m := by
    have bound : v<2*m^2 := by dsimp only [v]; omega
    exact bound.trans_eq (by ring)
  have positive : 0 < m := by dsimp [m]; omega
  have index : v/m<2*m := (Nat.div_lt_iff_lt_mul positive).mpr bounded
  have small := Nat.mod_lt v positive
  refine ⟨((v%m:ℕ):ZMod (sharpOrder n)),mem_image.mpr ⟨v%m,mem_range.mpr small,by simp⟩,
    ((2*n+2+(v/m)*m:ℕ):ZMod (sharpOrder n)),mem_image.mpr ⟨v/m,mem_range.mpr index,rfl⟩,?_⟩
  have split := Nat.mod_add_div v m
  have restore : v+ℓ=t := Nat.sub_add_cancel low
  have e : v%m+(2*n+2+(v/m)*m)=t+1 := by
    rw [Nat.mul_comm (v/m) m]
    dsimp only [ℓ] at restore
    omega
  rw [←Nat.cast_add,e]
  simpa using lift

theorem sharp_family (n : ℕ) :
    (sharpLong n).card=n+2 ∧ (sharpShort n).card=2*(n+2) ∧
    (coreRows (sharpLong n) (sharpShort n) (fun _=>2))ᶜ.card=2*(n+2)^2 ∧
    certificateCost (sharpLong n) (sharpShort n) (fun _=>2) (fun _=>2)=3*(n+2:ℕ) := by
  have long : (sharpLong n).card=n+2 := natBlock_card (by have := room n; omega)
  have short := sharp_short_card n
  have rows : coreRows (sharpLong n) (sharpShort n) (fun _=>2)=natBlock (sharpOrder n) 1 (2*n+1) := by
    simpa [coreRows,unitSites,sharpLong] using strict_initial n (room n)
  have core := natBlock_card (M:=sharpOrder n) (a:=1) (m:=2*n+1) (by have := room n; omega)
  have budget := card_add_card_compl (coreRows (sharpLong n) (sharpShort n) (fun _=>2))
  rw [ZMod.card] at budget
  change _=(2*(n+2)^2+(2*n+1)) at budget
  have count : (coreRows (sharpLong n) (sharpShort n) (fun _=>2)).card=2*n+1 := rows ▸ core
  refine ⟨long,short,by omega,?_⟩
  simp [certificateCost,charge,long,short]
  ring

#print axioms sharp_short_card
#print axioms sharp_repairs
#print axioms sharp_family
end Green33WeightedFrontier
