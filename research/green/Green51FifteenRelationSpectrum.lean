import Green51SeventeenProfiles

/-! # The possible weight distributions for length-fifteen avoiding sets -/
open Finset Green50Downsets Green50Sharp Green51WeightTransform Green51ShortenedProfiles
open Green51ElevenDimensions
open scoped Classical
namespace Green51FifteenProfiles
local notation "F" => ZMod 2
private abbrev weights : Finset ℕ := {0,8,10,12,14}
private noncomputable def dualCount (C : Submodule F (Cube 15)) (S : Finset ℕ) :=
  ((dualWords C).filter fun z => (supp z).card∈S).card

theorem spectrum (C : Submodule F (Cube 15)) (rank : 3≤Module.finrank F C)
    (allowed : ∀c:C,(supp c.val).card∈weights) :
    (Module.finrank F C,Green51ShortenedProfiles.multiplicity C 8,Green51ShortenedProfiles.multiplicity C 10,
      Green51ShortenedProfiles.multiplicity C 12,Green51ShortenedProfiles.multiplicity C 14)∈
      ({(4,15,0,0,0),(3,7,0,0,0),(3,6,0,1,0),(3,5,2,0,0)}:Finset (ℕ×ℕ×ℕ×ℕ×ℕ)) := by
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
  let row (S : Finset ℕ) (w : ℕ) : ℤ := ∑ j∈S,coefficient 15 w j
  have transform (S : Finset ℕ) := (dual_count C ev S).trans (sumCode (row S))
  have total := sumCode fun _ => 1
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul] at total
  have first := transform {1}
  change (Fintype.card C:ℤ)*dualCount C {1} = _ at first
  rw [show row {1} 0=(15:ℤ) by decide +kernel,show row {1} 8=(-1:ℤ) by decide +kernel,
      show row {1} 10=(-5:ℤ) by decide +kernel,show row {1} 12=(-9:ℤ) by decide +kernel,
      show row {1} 14=(-13:ℤ) by decide +kernel] at first
  have nonneg : 0≤(Fintype.card C:ℤ)*dualCount C {1} := by positivity
  generalize h8 : Green51ShortenedProfiles.multiplicity C 8 = a at *
  generalize h10 : Green51ShortenedProfiles.multiplicity C 10 = b at *
  generalize h12 : Green51ShortenedProfiles.multiplicity C 12 = c at *
  generalize h14 : Green51ShortenedProfiles.multiplicity C 14 = d at *
  have hi : Fintype.card C≤16 := by omega
  have range : Module.finrank F C=3 ∨ Module.finrank F C=4 := by
    by_contra! bad
    have big := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤Module.finrank F C by omega)
    rw [Module.card_eq_pow_finrank (K:=F),ZMod.card] at hi
    omega
  simp only [mem_insert,mem_singleton,Prod.mk.injEq]
  rcases range with dim|dim
  · have size : Fintype.card C=8 := by rw [Module.card_eq_pow_finrank (K:=F),dim,ZMod.card];rfl
    rw [size] at first total
    omega
  · have size : Fintype.card C=16 := by rw [Module.card_eq_pow_finrank (K:=F),dim,ZMod.card];rfl
    rw [size] at first total nonneg
    omega
end Green51FifteenProfiles
#print axioms Green51FifteenProfiles.spectrum
