import HosoyaAffineSquareClasses

/-! In any translated interval only logarithmically many affine samples can
lack a private odd prime outside the prescribed modulus at some site. -/
namespace Arxiv.«2211.10788».HosoyaAffineAlgebra
open Finset HosoyaCharacterWindows
open scoped Classical

def budget (T : Finset AffineSite) (m : ℕ) :=
  ∑ u∈T,(localCost T u m).divisors.card*(4+u.step)

theorem exceptional_parameters (T : Finset AffineSite) (steps : ∀ v∈T,0<v.step)
    {m : ℕ} (hm : 0 < m) (a r : ℕ) :
    ((Ico a (a+4*2^r)).filter (fun t => ¬privateOdd T (fun u => u.value t) m)).card≤
      budget T m*(r+1) := by
  classical
  let B (u : AffineSite) := (Ico a (a+4*2^r)).filter fun t => ¬PrivateAt T u m t
  have sub : ((Ico a (a+4*2^r)).filter (fun t => ¬privateOdd T (fun u => u.value t) m)) ⊆
      T.biUnion B := by
    intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    by_contra no
    apply h
    intro u hu
    by_contra bad
    exact no (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨ht,bad⟩⟩)
  calc _ ≤ _ := card_le_card sub
       _ ≤ ∑ u∈T,(B u).card := card_biUnion_le
       _ ≤ ∑ u∈T,(localCost T u m).divisors.card*(4+u.step)*(r+1) := by
         apply sum_le_sum
         intro u hu
         refine (affine_site_exception hu steps hm a r).trans ?_
         rw [Nat.mul_assoc]
         apply Nat.mul_le_mul_left
         nlinarith
       _ = _ := by rw [budget,sum_mul]

/-- Every positive-step parameter progression contains a simultaneous good
sample, even when its initial residue and excluded prime set are prescribed. -/
theorem good_in_class (T : Finset AffineSite) (steps : ∀ v∈T,0<v.step)
    (a d m : ℕ) (hd : 0<d) (hm : 0 < m) :
    ∃ j,privateOdd T (fun u => u.value (a+d*j)) m := by
  classical
  let C := budget T m
  let L := 4*d*(C+1)
  let r := 2*L
  let count := C*(r+1)+1
  have quad : L^2≤2^r := by
    have h := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=L)).le 2
    simpa only [r,←pow_mul,Nat.mul_comm L 2] using h
  have room : d*count≤4*2^r := by
    have he : d*count=d*C*(2*L+1)+d := by dsimp [count,r];ring
    rw [he]
    have le : d*C+d≤L := by dsimp [L];nlinarith
    nlinarith [Nat.mul_le_mul_right L le]
  by_contra! never
  let bad := (Ico a (a+4*2^r)).filter fun t => ¬privateOdd T (fun u => u.value t) m
  have inj : Function.Injective (fun j : ℕ => a+d*j) :=
    (show StrictMono (fun j : ℕ => a+d*j) from fun _ _ h =>
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h hd) _).injective
  have collide : (range count).card≤bad.card := by
    apply card_le_card_of_injOn _ _ inj.injOn
    intro j hj
    have high := Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hd
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right a _,Nat.add_lt_add_left (high.trans_le room) a⟩,never j⟩
  have top := exceptional_parameters T steps hm a r
  change bad.card≤C*(r+1) at top
  rw [card_range] at collide
  dsimp [count] at collide
  omega

#print axioms exceptional_parameters
#print axioms good_in_class
end Arxiv.«2211.10788».HosoyaAffineAlgebra
