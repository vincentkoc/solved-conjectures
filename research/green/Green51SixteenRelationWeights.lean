import Green51SeventeenProfiles

/-! # The possible weight distributions for length-sixteen avoiding sets -/
open Finset Green50Downsets Green50Sharp Green51WeightTransform Green51ShortenedProfiles
open Green51ElevenDimensions
open scoped Classical
namespace Green51SixteenProfiles
local notation "F" => ZMod 2
private abbrev weights : Finset ℕ := {0,8,10,12,14}
private noncomputable def dualCount (C : Submodule F (Cube 16)) (S : Finset ℕ) :=
  ((dualWords C).filter fun z => (supp z).card∈S).card

theorem spectrum (C : Submodule F (Cube 16)) (rank : 4≤Module.finrank F C)
    (allowed : ∀c:C,(supp c.val).card∈weights) :
    Module.finrank F C=4 ∧
      (Green51ShortenedProfiles.multiplicity C 10,Green51ShortenedProfiles.multiplicity C 12,
       Green51ShortenedProfiles.multiplicity C 14)∈({(0,0,0),(0,2,0),(4,0,0)}:Finset (ℕ×ℕ×ℕ)) := by
  classical
  have mu0 : Green51ShortenedProfiles.multiplicity C 0 = 1 := by
    have eq : (univ.filter fun c : C => (supp c.val).card = 0) = {0} := by
      ext c
      simp only [mem_filter,mem_univ,true_and,card_eq_zero,mem_singleton]
      constructor
      · intro h;apply Subtype.ext;funext i;by_contra! e
        have hi : i ∈ supp c.val := mem_filter.mpr ⟨mem_univ _,e⟩
        rw [h] at hi; exact notMem_empty i hi
      · rintro rfl;simp [supp]
    rw [Green51ShortenedProfiles.multiplicity,eq,card_singleton]
  have sumCode (g : ℕ → ℤ) : (∑ c:C,g (supp c.val).card) =
      g 0+g 8*Green51ShortenedProfiles.multiplicity C 8+g 10*Green51ShortenedProfiles.multiplicity C 10+g 12*Green51ShortenedProfiles.multiplicity C 12+
      g 14*Green51ShortenedProfiles.multiplicity C 14 := by
    calc
      _ = ∑ c:C,∑ j∈weights,if (supp c.val).card=j then g j else 0 := by
        apply sum_congr rfl; intro c _; simp [allowed c]
      _ = ∑ j∈weights,g j*Green51ShortenedProfiles.multiplicity C j := by
        rw [sum_comm];apply sum_congr rfl;intro j _;simp [Green51ShortenedProfiles.multiplicity,sum_ite,mul_comm]
      _ = _ := by simp [weights,mu0,add_assoc]
  have ev (c : C) : Even (supp c.val).card := by
    have al := allowed c
    simp only [weights,mem_insert,mem_singleton] at al
    rw [even_iff_two_dvd];omega
  let row (S : Finset ℕ) (w : ℕ) : ℤ := ∑ j∈S,coefficient 16 w j
  have transform (S : Finset ℕ) := (dual_count C ev S).trans (sumCode (row S))
  have total := sumCode fun _ => 1
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul] at total
  let q : C → F := fun c => pairParity c.val
  have same : (univ.filter fun c:C => q c=1) =
      (univ.filter fun c:C => (supp c.val).card=10) ∪ (univ.filter fun c:C => (supp c.val).card=14) := by
    ext x
    simp only [mem_union,mem_filter,mem_univ,true_and]
    have h := allowed x
    simp only [weights,mem_insert,mem_singleton] at h
    rcases h with h|h|h|h|h <;> rw [show q x = _ from pairParity_eq x.val,h] <;> decide
  have dis : Disjoint (univ.filter fun c:C => (supp c.val).card=10) (univ.filter fun c:C => (supp c.val).card=14) :=
    disjoint_left.mpr (fun _ hx hy => by have a := (mem_filter.mp hx).2;have b := (mem_filter.mp hy).2;omega)
  have sq : (univ.filter fun c:C => q c=1).card=
      Green51ShortenedProfiles.multiplicity C 10+Green51ShortenedProfiles.multiplicity C 14 := by
    rw [same,card_union_of_disjoint dis];rfl
  have quarter (pos : 0<Green51ShortenedProfiles.multiplicity C 10+Green51ShortenedProfiles.multiplicity C 14) :
      Fintype.card C≤4*(Green51ShortenedProfiles.multiplicity C 10+Green51ShortenedProfiles.multiplicity C 14) := by
    obtain ⟨z,hz⟩ := card_pos.mp (sq.symm ▸ pos)
    have h := quadratic_quarter q (by simp [q,pairParity_eq,supp]) ⟨z,(mem_filter.mp hz).2⟩
      (fun x a b => pairParity_second x.val a.val b.val)
    rwa [sq] at h
  have first := transform {1}
  have second := transform {2}
  change (Fintype.card C:ℤ)*dualCount C {1} = _ at first
  change (Fintype.card C:ℤ)*dualCount C {2} = _ at second
  rw [show row {1} 0 = (16:ℤ) by decide +kernel, show row {1} 8 = (0:ℤ) by decide +kernel,
    show row {1} 10 = (-4:ℤ) by decide +kernel,show row {1} 12 = (-8:ℤ) by decide +kernel,
    show row {1} 14 = (-12:ℤ) by decide +kernel] at first
  rw [show row {2} 0 = (120:ℤ) by decide +kernel, show row {2} 8 = (-8:ℤ) by decide +kernel,
    show row {2} 10 = (0:ℤ) by decide +kernel,show row {2} 12 = (24:ℤ) by decide +kernel,
    show row {2} 14 = (64:ℤ) by decide +kernel] at second
  have lo : 16≤Fintype.card C := by
    rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0<2) rank
  have nonneg₁ : 0≤(Fintype.card C:ℤ)*dualCount C {1} := by positivity
  have nonneg₂ : 0≤(Fintype.card C:ℤ)*dualCount C {2} := by positivity
  generalize h8 : Green51ShortenedProfiles.multiplicity C 8 = a at *
  generalize h10 : Green51ShortenedProfiles.multiplicity C 10 = b at *
  generalize h12 : Green51ShortenedProfiles.multiplicity C 12 = c at *
  generalize h14 : Green51ShortenedProfiles.multiplicity C 14 = d at *
  have hi : Fintype.card C<32 := by by_cases pos : 0<b+d <;> [specialize quarter pos; skip] <;> omega
  have dim : Module.finrank F C=4 := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤Module.finrank F C by omega)
    rw [Module.card_eq_pow_finrank (K:=F),ZMod.card] at hi
    omega
  have nc : Fintype.card C=16 := by rw [Module.card_eq_pow_finrank (K:=F),dim,ZMod.card];rfl
  rw [nc] at first quarter
  refine ⟨dim,?_⟩
  simp only [mem_insert,mem_singleton,Prod.mk.injEq]
  by_cases pos : 0<b+d <;> [specialize quarter pos; skip] <;> omega

end Green51SixteenProfiles
#print axioms Green51SixteenProfiles.spectrum
