import HosoyaPrimitiveQuadraticParity

/-! On every inert prime, or whenever both coindices are odd, the dyadic part of equal order is a quadratic test. -/
namespace Arxiv.«2211.10788».PrimeIndexStrata
open DicksonDivisors DicksonDivisors.PrimeFieldTrace HosoyaCoindexFibres JointCoindexLaw SimultaneousPrimitive
noncomputable section

theorem inert_group_size {p : ℕ} [hp : Fact p.Prime] (large : 11<p) (inert : ¬IsSquare (5:ZMod p)) :
    groupSize p=p+1 := by
  unfold groupSize
  apply if_neg
  intro dv
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  obtain ⟨u,nz,trU⟩ := lift_trace (f (-3))
  have power : u^(p-1)=1 := by
    rw [←trace_two (pow_ne_zero _ nz),←D_lift nz,trU,←map_D,←(map_ofNat f 2),f.injective.eq_iff]
    exact (base_two (by omega : p≠5) _).mpr dv
  have fixed : u^p=u := (in_torus hp.out.pos false nz).mp power
  obtain ⟨z,hz⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr fixed)
  let x : ZMod p := z
  have ex : f x=u := by simpa [f,x] using hz
  have xn : x≠0 := fun h => nz (by rw [←ex,h,map_zero])
  have tx : x+x⁻¹= -3 := f.injective (by simpa [tr,map_inv₀,ex] using trU)
  apply inert
  refine ⟨x-x⁻¹,?_⟩
  linear_combination -(x+x⁻¹-3)*tx+4*(mul_inv_cancel₀ xn)

theorem dyadic_gate {p : ℕ} [hp : Fact p.Prime] (large : 11<p)
    (stratum : ¬IsSquare (-1:ZMod p) ∨ ¬IsSquare (5:ZMod p)) :
    (∀ e : ℕ, 2^e∣coindex p ↔ 2^e∣targetIndex p) ↔ IsSquare (-11:ZMod p) := by
  rw [minus_eleven_square large,←source_even large,←target_even large]
  constructor
  · intro all
    simpa using all 1
  · intro parity e
    rcases e with _|(_|k)
    · simp
    · simpa using parity
    · have four : 4∣2^(k+2) := by rw [pow_add];exact dvd_mul_left 4 _
      by_cases odd : ¬IsSquare (-1:ZMod p)
      · have a := mt (source_even large).mp odd
        have b := mt parity.mpr a
        constructor <;> intro h
        · exact False.elim (a ((show 2∣4 by decide).trans (four.trans h)))
        · exact False.elim (b ((show 2∣4 by decide).trans (four.trans h)))
      · have sq := not_not.mp odd
        have mod4 := FiniteField.isSquare_neg_one_iff.mp sq
        rw [ZMod.card] at mod4
        have pr := hp.out.odd_of_ne_two (by omega)
        obtain ⟨t,ht⟩ := pr
        have no : ¬4∣groupSize p := by rw [inert_group_size large (stratum.resolve_left odd)];omega
        have da : coindex p∣groupSize p := Nat.div_dvd_of_dvd (order_divisors large).2
        have db : targetIndex p∣groupSize p := Nat.div_dvd_of_dvd (order_divisors large).1
        exact ⟨fun h => (no (four.trans (h.trans da))).elim,fun h => (no (four.trans (h.trans db))).elim⟩

#print axioms inert_group_size
#print axioms dyadic_gate
end
end Arxiv.«2211.10788».PrimeIndexStrata
