import Green39DirectedGapMarks
import Green39DirectionIntersections

/-! # Uniform intersections and conflicts between directed cyclic windows -/

open Finset Green39DirectedGapMarks Green39DirectionIntersections
open scoped Classical Pointwise

namespace Green39ProgressionWindowGeometry

def shape (p m : ℕ) : Finset (ZMod p) := (range m).image (fun j : ℕ => ((j+1:ℕ):ZMod p))

def differences (p m : ℕ) : Finset (ZMod p) := (shape p m-shape p m).erase 0

theorem differences_bound (p m : ℕ) : (differences p m).card ≤ 2*m+1 := by
  let V := (range (2*m+1)).image (fun j : ℕ => (j:ZMod p)-(m:ZMod p))
  have sub : differences p m ⊆ V := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ((mem_erase.mp hx).2)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have im := mem_range.mp hi
    have jm := mem_range.mp hj
    refine mem_image.mpr ⟨i+(m-j),mem_range.mpr (by omega),?_⟩
    simp only [Nat.cast_add,Nat.cast_sub jm.le,Nat.cast_one];ring
  exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)

theorem form {p : ℕ} (a d : ZMod p) (m : ℕ) :
    window a d m=(shape p m).image (fun w => a+d*w) := by simp [window,shape,image_image,Function.comp_def]

theorem size {p m : ℕ} [Fact p.Prime] (a : ZMod p) {d : ZMod p} (nz : d≠0) (room : m<p) :
    (window a d m).card=m := by
  unfold window;rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  have eq' : ((i+1:ℕ):ZMod p)=((j+1:ℕ):ZMod p) := mul_left_cancel₀ nz (add_left_cancel eq)
  have ip : i+1<p := by have := mem_range.mp hi;omega
  have jp : j+1<p := by have := mem_range.mp hj;omega
  have val := congrArg ZMod.val eq'
  rw [ZMod.val_natCast_of_lt ip,ZMod.val_natCast_of_lt jp] at val
  omega

theorem away {p m : ℕ} [Fact p.Prime] (a : ZMod p) {d : ZMod p} (nz : d≠0) (room : m<p) :
    a∉window a d m := by
  intro h;obtain ⟨j,hj,e⟩ := mem_image.mp h
  have zero : ((j+1:ℕ):ZMod p)=0 := (mul_eq_zero.mp (add_eq_left.mp e)).resolve_left nz
  have small : j+1<p := by have := mem_range.mp hj;omega
  have val := congrArg ZMod.val zero
  simp only [ZMod.val_natCast_of_lt small,ZMod.val_zero] at val
  omega

theorem reverse {p m : ℕ} {a b e : ZMod p} (hit : a∈window b e m) : b∈window a (-e) m := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
  exact mem_image.mpr ⟨j,hj,by ring⟩

theorem common {p m : ℕ} [Fact p.Prime] (a b d e : ZMod p) (dn : d≠0) (en : e≠0) :
    ((window a d m) ∩ (window b e m)).card ≤ 1+overlap (differences p m) (e/d) := by
  let W := shape p m
  let f := fun x : ZMod p => x/d
  have inj : Function.Injective f := fun x y eq => (div_left_inj' dn).mp eq
  have normalize (a u : ZMod p) : (window a u m).image f=W.image (fun w => a/d+(u/d)*w) := by
    rw [form,image_image];apply image_congr;intro w _
    dsimp [f];ring
  have one : (window a d m).image f=W.image (fun w => a/d+w) := by simpa [dn] using normalize a d
  have h := translated W (a/d) (b/d) (e/d) (div_ne_zero en dn)
  rw [← card_image_of_injective (window a d m ∩ window b e m) inj]
  have sub : (window a d m ∩ window b e m).image f ⊆ (window a d m).image f ∩ (window b e m).image f := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hy).1,mem_image_of_mem _ (mem_inter.mp hy).2⟩
  apply (card_le_card sub).trans
  rwa [one,normalize]

#print axioms differences_bound
#print axioms size
#print axioms away
#print axioms common

end Green39ProgressionWindowGeometry
