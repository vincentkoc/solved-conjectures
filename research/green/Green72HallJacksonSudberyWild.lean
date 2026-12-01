import Green72LiftedGridIncidences
import FormalConjectures.GreensOpenProblems.«72»

/-! Hall, Jackson, Sudbery and Wild's 1975 no-three-in-line construction for Green's extremum. -/
namespace Green72HallJacksonSudberyWild
open Green72 Green72ThreeCornerLift Green72CentralWindow Green72LiftedGridIncidences Finset
open scoped Classical

theorem cross_of_collinear {t : Finset (ℕ × ℕ)} {P Q R : ℕ × ℕ} (pP : P∈t) (pQ : Q∈t) (pR : R∈t)
    (col : Collinear ℝ ({z | ∃ i∈t, z=((i.1:ℝ),(i.2:ℝ))} : Set (ℝ × ℝ))) :
    ((Q.1:ℤ)-P.1)*((R.2:ℤ)-P.2)=((Q.2:ℤ)-P.2)*((R.1:ℤ)-P.1) := by
  obtain ⟨o,d,param⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  obtain ⟨a,A⟩ := param _ ⟨P,pP,rfl⟩
  obtain ⟨b,B⟩ := param _ ⟨Q,pQ,rfl⟩
  obtain ⟨c,C⟩ := param _ ⟨R,pR,rfl⟩
  have proj {X : ℕ × ℕ} {s : ℝ} (E : ((X.1:ℝ),(X.2:ℝ))=s • d +ᵥ o) :
      (X.1:ℝ)=s*d.1+o.1 ∧ (X.2:ℝ)=s*d.2+o.2 :=
    ⟨congrArg Prod.fst E,congrArg Prod.snd E⟩
  have realDet : ((Q.1:ℝ)-P.1)*((R.2:ℝ)-P.2)=((Q.2:ℝ)-P.2)*((R.1:ℝ)-P.1) := by
    rw [(proj A).1,(proj A).2,(proj B).1,(proj B).2,(proj C).1,(proj C).2]
    ring
  exact_mod_cast realDet

variable {p : ℕ} [Fact p.Prime]

def lattice (h : ℤ) (c : (ZMod p)ˣ) (s : (ZMod p)ˣ × Fin 3) :=
  point h (s.1 : ZMod p) ((c/s.1 : (ZMod p)ˣ) : ZMod p) s.2

def place (h : ℤ) (c : (ZMod p)ˣ) (s : (ZMod p)ˣ × Fin 3) : ℕ × ℕ :=
  (((lattice h c s).1+h).toNat,(lattice h c s).2.toNat)

theorem coordinates {h : ℤ} (hp : (p:ℤ)=2*h+1) (c : (ZMod p)ˣ) (s : (ZMod p)ˣ × Fin 3) :
    ((place h c s).1:ℤ)=(lattice h c s).1+h ∧ ((place h c s).2:ℤ)=(lattice h c s).2 ∧
    (place h c s).1<2*p ∧ (place h c s).2<2*p := by
  obtain ⟨lx,ux,ly,uy⟩ := bounds hp (val_bounds s.1.ne_zero) (val_bounds (c/s.1).ne_zero) s.2
  change 0≤(lattice h c s).1+h at lx
  change (lattice h c s).1+h<2*(p:ℤ) at ux
  change 0≤(lattice h c s).2 at ly
  change (lattice h c s).2<2*(p:ℤ) at uy
  unfold place
  dsimp only
  rw [Int.toNat_of_nonneg lx,Int.toNat_of_nonneg ly]
  exact ⟨rfl,rfl,by omega,by omega⟩

theorem injective_place {h : ℤ} (hp : (p:ℤ)=2*h+1) (c : (ZMod p)ˣ) :
    Function.Injective (place h c) := by
  intro s t E
  have S := coordinates hp c s
  have T := coordinates hp c t
  have Eq : lattice h c s=lattice h c t := by
    apply Prod.ext
    · have H := congrArg (fun z : ℕ × ℕ => (z.1:ℤ)) E
      change ((place h c s).1:ℤ)=((place h c t).1:ℤ) at H
      rw [S.1,T.1] at H
      exact add_right_cancel H
    · simp only [← S.2.1, ← T.2.1,E]
  obtain ⟨e,_,i⟩ := eq_components Eq
  exact Prod.ext (Units.ext e) i

theorem prime_window {N : ℕ} (hN : 2*p≤N) (odd : Odd p) (c : (ZMod p)ˣ) :
    ∃ S : Finset (ℕ × ℕ), AllowedSet 3 N S ∧ S.card=3*(p-1) := by
  classical
  obtain ⟨h,form⟩ := odd
  have hp : (p:ℤ)=2*(h:ℤ)+1 := by exact_mod_cast form
  let f := place (h:ℤ) c
  let S := univ.image f
  refine ⟨S,⟨?_,?_⟩,?_⟩
  · intro P mem
    obtain ⟨s,_,rfl⟩ := mem_image.mp mem
    have H := coordinates hp c s
    exact ⟨H.2.2.1.trans_le hN,H.2.2.2.trans_le hN⟩
  · intro t sub count col
    obtain ⟨P,Q,R,pq,pr,qr,eq⟩ := card_eq_three.mp count
    have Pmem : P∈t := by simp [eq]
    have Qmem : Q∈t := by simp [eq]
    have Rmem : R∈t := by simp [eq]
    have line := cross_of_collinear Pmem Qmem Rmem col
    obtain ⟨s,_,rfl⟩ := mem_image.mp (sub Pmem)
    obtain ⟨u,_,rfl⟩ := mem_image.mp (sub Qmem)
    obtain ⟨v,_,rfl⟩ := mem_image.mp (sub Rmem)
    dsimp only [f] at line
    have integral : aligned (lattice h c s) (lattice h c u) (lattice h c v) := by
      rw [(coordinates hp c s).1,(coordinates hp c s).2.1,(coordinates hp c u).1,
        (coordinates hp c u).2.1,(coordinates hp c v).1,(coordinates hp c v).2.1] at line
      simpa [aligned] using line
    have product (w : (ZMod p)ˣ × Fin 3) : (w.1 : ZMod p)*((c/w.1 : (ZMod p)ˣ) : ZMod p)=c := by
      exact congrArg (fun z : (ZMod p)ˣ => (z:ZMod p))
        (show w.1*(c/w.1)=c by rw [mul_comm,div_mul_cancel])
    have place_eq {i j : (ZMod p)ˣ × Fin 3} (E : lattice h c i=lattice h c j) : f i=f j := by
      simp only [f,place,E]
    rcases no_triple hp c.ne_zero (product s) (product u) (product v) s.2 u.2 v.2 integral with E | E | E
    · exact pq (place_eq E)
    · exact pr (place_eq E)
    · exact qr (place_eq E)
  · rw [Finset.card_image_of_injective _ (injective_place hp c)]
    simp [Fintype.card_prod,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime),Nat.mul_comm]

theorem lower_bound {N : ℕ} (hN : 2*p≤N) (odd : Odd p) :
    3*(p-1) ≤ AllowedSetSize 3 N := by
  obtain ⟨S,H,C⟩ := prime_window hN odd (1 : (ZMod p)ˣ)
  apply le_csSup (a := 3*(p-1))
  · use N*N
    rintro n ⟨s,rfl,hs⟩
    have sub : s ⊆ (range N ×ˢ range N) := by
      intro a mem
      simpa using hs.is_bounded a mem
    simpa using card_le_card sub
  · exact ⟨S,C.symm,H⟩

#print axioms Green72HallJacksonSudberyWild.cross_of_collinear
#print axioms Green72HallJacksonSudberyWild.lattice
#print axioms Green72HallJacksonSudberyWild.place
#print axioms Green72HallJacksonSudberyWild.coordinates
#print axioms Green72HallJacksonSudberyWild.injective_place
#print axioms Green72HallJacksonSudberyWild.prime_window
#print axioms Green72HallJacksonSudberyWild.lower_bound
end Green72HallJacksonSudberyWild
