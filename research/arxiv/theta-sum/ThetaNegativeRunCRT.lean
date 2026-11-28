import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-! Allocate disjoint prime factors to successive odd integers within a bounded interval. -/
namespace Arxiv.«2501.03234».ThetaNegativeRunCRT
open Finset
noncomputable section

private theorem crt {I : Type*} [Fintype I] (p : I ↪ ℕ) (hp : ∀ i,(p i).Prime)
    (a : (i : I) → ZMod (p i)) : ∃ b : ℕ,b < ∏ i,p i ∧ ∀ i,(b:ZMod (p i))=a i := by
  classical
  let (i : I) : NeZero (p i) := ⟨(hp i).ne_zero⟩
  let v (i : I) := (a i).val
  have hn (i : I) (_ : i∈(univ : Finset I)) : p i≠0 := (hp i).ne_zero
  have hc : Set.Pairwise (↑(univ : Finset I)) (fun i j => (p i).Coprime (p j)) :=
    fun i _ j _ hij => (Nat.coprime_primes (hp i) (hp j)).mpr (p.injective.ne hij)
  let b := Nat.chineseRemainderOfFinset v p univ hn hc
  refine ⟨b.val,Nat.chineseRemainderOfFinset_lt_prod v p hn hc,fun i => ?_⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (b.prop i (mem_univ i))
  simpa only [v,ZMod.natCast_zmod_val] using h

def pool (P Y : ℕ) := (Nat.primesLE Y).filter (P≤·)

theorem allocate {P Y r k : ℕ} (hP : 3≤P) (hsize : r*k≤(pool P Y).card) (X : ℕ) :
    ∃ n : ℕ,X<n ∧ n≤X+2*Y^(r*k) ∧ Odd n ∧ ∀ i<r,∃ s : Finset ℕ,
      s.card=k ∧ ∀ p∈s,p.Prime ∧ p∣n+2*i ∧ P≤p := by
  classical
  let I := Fin r × Fin k
  have hcap : Fintype.card I≤Fintype.card ↥(pool P Y) := by simpa [I] using hsize
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcap
  let t (i : I) := (e i).val
  have ht (i : I) : (t i).Prime ∧ P≤t i ∧ t i≤Y := by
    have h := mem_filter.mp (e i).prop
    exact ⟨(Nat.mem_primesLE.mp h.1).2,h.2,(Nat.mem_primesLE.mp h.1).1⟩
  let p : Option I → ℕ := fun o => o.elim 2 t
  have inj : Function.Injective p := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => have := (ht j).2.1;change 2=t j at hij;omega
    | some i =>
      cases j with
      | none => have := (ht i).2.1;change t i=2 at hij;omega
      | some j => exact congrArg some (e.injective (Subtype.ext hij))
  let g : Option I ↪ ℕ := ⟨p,inj⟩
  have prime (i : Option I) : (g i).Prime := by cases i with
    | none => exact Nat.prime_two
    | some i => exact (ht i).1
  let a (o : Option I) : ZMod (g o) := match o with
    | none => 1-(X+1:ℕ)
    | some i => -((X+1+2*(i.1:ℕ):ℕ):ZMod (g (some i)))
  obtain ⟨b,hb,hm⟩ := crt g prime a
  have hprod : ∏ i,g i≤2*Y^(r*k) := by
    rw [Fintype.prod_option];change 2*∏ i : I,t i≤_
    gcongr
    calc _ ≤ ∏ _i : I,Y := prod_le_prod' (fun i _ => (ht i).2.2)
         _ = Y^(r*k) := by simp [I]
  let n := X+1+b
  have hn : Odd n := by
    have h := hm none
    change (b:ZMod 2)=1-((X+1:ℕ):ZMod 2) at h
    have hz : (n:ZMod 2)=1 := by dsimp only [n];push_cast at h ⊢;linear_combination h
    exact Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff' n 1 2).mp (by simpa using hz))
  refine ⟨n,by dsimp [n];omega,by dsimp [n];omega,hn,?_⟩
  intro i hi
  let pick : Fin k ↪ ℕ := ⟨fun j => t (⟨i,hi⟩,j),fun j l he =>
    congrArg Prod.snd (e.injective (Subtype.ext he))⟩
  refine ⟨univ.map pick,by simp,?_⟩
  intro p hp
  obtain ⟨j,_,rfl⟩ := mem_map.mp hp
  let x : I := (⟨i,hi⟩,j)
  have h := hm (some x)
  change (b:ZMod (t x))= -((X+1+2*i:ℕ):ZMod (t x)) at h
  refine ⟨(ht x).1,(ZMod.natCast_eq_zero_iff _ _).mp ?_,(ht x).2.1⟩
  change ((n+2*i:ℕ):ZMod (t x))=0
  dsimp only [n];push_cast at h ⊢;linear_combination h

#print axioms allocate
end
end Arxiv.«2501.03234».ThetaNegativeRunCRT
