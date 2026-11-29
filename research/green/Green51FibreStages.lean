import Green51FibreTestLift
import Green51SlopeProfiles

/-! # A compatible choice of quotient labels at each binary extension -/

open Finset Module
open scoped Classical
namespace Green51FibreLaws
open Green51SlopeFibres
local notation "F" => ZMod 2

structure Stage (m : ℕ) where
  label : Fin (2^m) → Cube (2*m-2)
  origin : mass label 0 = 2
  cover : ∀ w, 2 ≤ mass label w

noncomputable def seed : Stage 1 :=
  let p := (profiles 1 (by decide)).some
  ⟨p.label,p.origin,p.cover⟩

def Extends {m n : ℕ} (p : Stage m) (p' : Stage (m+n)) : Prop :=
  ∀ test : ℕ → ℕ, weighted p'.label test+2^m*(2^n-1)*test 1 =
    (2^n)^2*weighted p.label test+2^m*(2^n-1)*test (1+2^n/2)

theorem extend {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) (p : Stage m) :
    ∃ p' : Stage (m+n), Extends p p' := by
  classical
  let I := Fin (2^m)
  let G := Cube (2*m-2)
  let K := GaloisField 2 n
  letI : Fintype K := Fintype.ofFinite K
  have kn : Fintype.card K=2^n := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card 2 n (by omega)
  have kd : finrank F K=n := GaloisField.finrank 2 (by omega)
  let s : I ↪ K := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa only [I,Fintype.card_fin,kn] using (Nat.pow_le_pow_right (n:=2) (by decide) hn)))
  let e : Fin (2^(m+n)) ≃ I×K := Fintype.equivOfCardEq (by simp [I,kn,pow_add])
  let E : (G×K×K) ≃ₗ[F] Cube (2*(m+n)-2) := LinearEquiv.ofFinrankEq _ _ (by
    simp only [G,Cube,finrank_prod,finrank_fin_fun,kd];omega)
  let f := lineLabel p.label s
  let a := fun j => E (f (e j))
  have eq (w : G) (u v : K) : mass a (E (w,u,v)) = mass p.label w +
      if w=0 ∧ u≠0 ∧ ∃ i,s i*u=v then 2^n else 0 := by
    rw [show mass a (E (w,u,v))=mass f (w,u,v) from mass_transport e E.toAddEquiv f _,mass_lift,kn]
    split_ifs <;> rfl
  have atZero : mass a 0=2 := by
    have z : E (0,0,0)=0 := E.map_zero
    simpa [z,p.origin] using eq 0 0 0
  have all (z) : 2 ≤ mass a z := by
    obtain ⟨⟨w,u,v⟩,rfl⟩ := E.surjective z
    rw [eq];exact (p.cover w).trans (Nat.le_add_right ..)
  refine ⟨⟨a,atZero,all⟩,?_⟩
  intro test
  change weighted a test+_= _
  rw [show weighted a test=weighted f test from weighted_transport e E.toAddEquiv f test]
  simpa only [f,kn,I,Fintype.card_fin] using weighted_lift p.label s p.origin test

end Green51FibreLaws
#print axioms Green51FibreLaws.extend
