import CunninghamJointMomentResidues
import CunninghamPrimeProductModel

/-! The CRT main term is the exact mixed intersection probability for
independent uniform units at the small prime moduli. -/
namespace CunninghamChain.OrbitMoments
open Finset
open scoped Classical
noncomputable section

abbrev UnitDraw (S : Finset ℕ) := (q : S)→(ZMod (q:ℕ))ˣ

def unitWeight (S : Finset ℕ) (q : S) (_a : (ZMod (q:ℕ))ˣ) : ℝ := 1/((q:ℕ).totient:ℝ)

def unitAverage (S : Finset ℕ) [∀ q : S,NeZero (q:ℕ)] (F : UnitDraw S→ℝ) :=
  productAverage (unitWeight S) F

private theorem units_card (q : ℕ) [NeZero q] (A : Finset (ZMod q)) (ha : ∀ a∈A,IsUnit a) :
    (univ.filter fun a : (ZMod q)ˣ => (a:ZMod q)∈A).card=A.card := by
  apply card_bij (fun (a : (ZMod q)ˣ) _ => (a:ZMod q))
  · exact fun _ h => (mem_filter.mp h).2
  · intro a _ b _ eq
    exact Units.ext eq
  · intro a h
    obtain ⟨b,rfl⟩ := ha a h
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem unit_tuple (S : Finset ℕ) [∀ q : S,NeZero (q:ℕ)] {k : ℕ}
    (u : Fin k→S) (B : Fin k→(q : ℕ)→Finset (ZMod q))
    (unit : ∀ i,∀ a∈B i (u i),IsUnit a) :
    unitAverage S (fun ω => ∏ i,if (ω (u i):ZMod (u i:ℕ))∈B i (u i) then 1 else 0) =
      jointWeight (fun i => (u i:ℕ)) B := by
  let v (i : Fin k) := (u i:ℕ)
  let localTest (i : Fin k) (q : S) (a : (ZMod (q:ℕ))ˣ) : ℝ := if (a:ZMod (q:ℕ))∈B i q then 1 else 0
  let K (q : ℕ) : ℝ := ((commonClasses v B q).card:ℝ)/q.totient
  have sub : support v⊆S := by
    intro q h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (u i).2
  have eqv (q : S) (i : Fin k) : u i=q ↔ v i=(q:ℕ) := Subtype.ext_iff
  have factor (q : S) : (∑ a,unitWeight S q a *
      ∏ i∈univ.filter (fun i => u i=q),localTest i q a) =
      if (q:ℕ)∈support v then K q else 1 := by
    have qp : (0:ℝ)<(q:ℕ).totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos (q:ℕ))
    simp only [unitWeight,localTest,Finset.prod_boole,mem_filter,mem_univ,true_and,eqv]
    rw [←mul_sum]
    by_cases mem : (q:ℕ)∈support v
    · rw [if_pos mem]
      simp_rw [←common_iff v B mem]
      rw [sum_boole,units_card]
      · dsimp [K];ring
      · intro a ha
        obtain ⟨i,_,hi⟩ := mem_image.mp mem
        have iu : u i=q := (eqv q i).mpr hi
        obtain rfl := iu
        exact unit i a ((mem_filter.mp ha).2 i rfl)
    · rw [if_neg mem]
      have not (i : Fin k) : ¬v i=(q:ℕ) := fun h => mem (h ▸ mem_image_of_mem v (mem_univ i))
      simp [not,ZMod.card_units_eq_totient,qp.ne']
  change productAverage (unitWeight S) (fun ω => ∏ i,localTest i (u i) (ω (u i)))=_
  rw [average_tuple]
  simp_rw [factor]
  rw [prod_coe_sort S (fun q => if q∈support v then K q else 1),prod_ite_mem]
  simp [jointWeight,K,v,Finset.inter_eq_right.mpr sub]

#print axioms unit_tuple
end
end CunninghamChain.OrbitMoments
