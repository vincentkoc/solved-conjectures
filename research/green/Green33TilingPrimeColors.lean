import Green33CyclicTileMasks

/-! The prime-power partition for exact cyclic tilings (Coven--Meyerowitz).
Already the first prime cyclotomic polynomial colors every tiling edge. -/
namespace Green33CyclicTileParity
open Finset Polynomial

private theorem simple_factor {N : ℕ} [NeZero N] (p : ℕ) [Fact p.Prime] :
    ¬cyclotomic p ℤ * cyclotomic p ℤ ∣ ∑ i ∈ range N,(X:ℤ[X])^i := by
  intro twice
  have whole : cyclotomic p ℤ * cyclotomic p ℤ ∣ (X:ℤ[X])^N-1 :=
    (geom_sum_mul (X:ℤ[X]) N) ▸ dvd_mul_of_dvd_left twice (X-1)
  have overQ := Polynomial.map_dvd (Int.castRingHom ℚ) whole
  simp only [Polynomial.map_mul,map_cyclotomic_int,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_one] at overQ
  have sep : ((X:ℚ[X])^N-1).Separable := by
    simpa using separable_X_pow_sub_C (1:ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne N)) one_ne_zero
  exact (cyclotomic.irreducible_rat (Fact.out : p.Prime).pos).not_isUnit (sep.squarefree _ overQ)

/-- In a direct factorization of a cyclic group, precisely one of the two
integer masks vanishes at a primitive p-th root for every prime p dividing
the group order. Translations preserve this property. -/
theorem tile_color {N p : ℕ} [NeZero N] [Fact p.Prime] (div : p∣N)
    (A B : Finset (ZMod N))
    (tile : Function.Bijective (fun v : A × B => (v.1:ZMod N)+(v.2:ZMod N))) :
    (cyclotomic p ℤ ∣ tileMask A) ↔ ¬cyclotomic p ℤ ∣ tileMask B := by
  obtain ⟨W,prod,one⟩ := mask_product A B tile
  let F := cyclotomic p ℤ
  let J : ℤ[X] := ∑ i ∈ range N, X^i
  have hp := (Fact.out : p.Prime)
  have prime : Prime F := (cyclotomic.irreducible hp.pos).prime
  have divides : F∣J := cyclotomic_dvd_geom_sum_of_dvd ℤ div hp.ne_one
  obtain ⟨R,hr⟩ := divides
  change tileMask A*tileMask B=J*W at prod
  have nz : ¬ F∣W := by
    intro hw
    have at1 := Polynomial.eval_dvd (x:=(1:ℤ)) hw
    change eval 1 (cyclotomic p ℤ) ∣ eval 1 W at at1
    rw [eval_one_cyclotomic_prime,one] at at1
    have := Int.natCast_dvd_natCast.mp (show (p:ℤ) ∣ ((1:ℕ):ℤ) from at1)
    exact hp.not_dvd_one this
  constructor
  · rintro ⟨a,ha⟩ ⟨b,hb⟩
    rw [ha,hb,hr] at prod
    have cancel : F*(F*(a*b)) = F*(R*W) := by linear_combination prod
    have dv : F∣R*W := ⟨a*b,(mul_left_cancel₀ prime.ne_zero cancel).symm⟩
    have dr := (prime.dvd_mul.mp dv).resolve_right nz
    apply simple_factor (N:=N) p
    change F*F ∣ J
    rw [hr]
    exact mul_dvd_mul dvd_rfl dr
  · intro hb
    apply Or.resolve_right _ hb
    apply prime.dvd_mul.mp
    rw [prod]
    exact dvd_mul_of_dvd_left ⟨R,hr⟩ W

theorem no_three_tiles {N : ℕ} [NeZero N] (large : 1<N) (A B C : Finset (ZMod N))
    (ab : Function.Bijective (fun v : A × B => (v.1:ZMod N)+(v.2:ZMod N)))
    (bc : Function.Bijective (fun v : B × C => (v.1:ZMod N)+(v.2:ZMod N))) :
    ¬Function.Bijective (fun v : C × A => (v.1:ZMod N)+(v.2:ZMod N)) := by
  intro ca
  let p := N.minFac
  let _ : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have d : p∣N := Nat.minFac_dvd N
  have h1 := tile_color d A B ab
  have h2 := tile_color d B C bc
  have h3 := tile_color d C A ca
  tauto

#print axioms tile_color
#print axioms no_three_tiles
end Green33CyclicTileParity
