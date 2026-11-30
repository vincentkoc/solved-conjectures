import HosoyaTracePowerFibres
import HosoyaDicksonPrimeSupport

/-! The complete source root count is controlled by the Fibonacci coindex. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open DicksonDivisors DicksonDivisors.PrimeFieldTrace

noncomputable def groupSize (p : ℕ) [Fact p.Prime] :=
  if fibonacciStepRank p 1∣p-1 then p-1 else p+1

theorem source_card {p : ℕ} [hp : Fact p.Prime] (large : 11<p) (n : ℕ) :
    Nat.card {x : ZMod p // D n x=(-3)} =
      if (groupSize p).gcd n∣coindex p then (groupSize p).gcd n else 0 := by
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  obtain ⟨u,un,trace⟩ := lift_trace (f (-3))
  have eq3 : tr u=(-3:K) := by simpa only [map_neg,map_ofNat] using trace
  have asym : u≠u⁻¹ := by
    intro eq
    have sq : u^2=1 := by rw [pow_two];nth_rw 2 [eq];exact mul_inv_cancel₀ un
    rcases sq_eq_one_iff.mp sq with h|h
    · have ne : (5:K)≠0 := by
        exact_mod_cast (CharP.cast_eq_zero_iff K p 5).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      rw [h] at eq3
      simp only [tr,inv_one] at eq3
      exact ne (by linear_combination eq3)
    · rw [h] at eq3
      simp only [tr,inv_neg,inv_one] at eq3
      exact one_ne_zero (by linear_combination eq3)
  obtain ⟨b,orientU⟩ : ∃ b : Bool,u^p=orient b u := by
    rcases trace_orientation un trace with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let M := torusSize p b
  let z := fibonacciStepRank p 1
  have ur (i : ℕ) : u^i=1 ↔ z∣i := by
    rw [←trace_two (pow_ne_zero i un),←D_lift un,trace,←map_D,←(map_ofNat f 2),f.injective.eq_iff]
    exact base_two (by omega) i
  have size : groupSize p=M := by
    unfold groupSize
    cases b with
    | false =>
      apply if_pos
      exact (ur _).mp ((in_torus hp.out.pos false un).mpr orientU)
    | true =>
      apply if_neg
      intro dv
      exact asym (((in_torus hp.out.pos false un).mp ((ur _).mpr dv)).symm.trans orientU)
  have mp : 0 < M := by have := hp.out.one_lt;cases b <;> simp_all [M,torusSize]
  let : NeZero M := ⟨mp.ne'⟩
  let : NeZero (M:K) := ⟨by cases b <;> simp [M,torusSize,Nat.cast_sub hp.out.one_lt.le]⟩
  have um := (in_torus hp.out.pos b un).mpr orientU
  let U : rootsOfUnity M K := ⟨Units.mk0 u un,(mem_rootsOfUnity' _ _).mpr um⟩
  have coe_pow (i : ℕ) : U^i=1 ↔ u^i=1 := by
    rw [←(rootsOfUnity.coe_injective (n:=M) (M:=K)).eq_iff]
    rfl
  have prim : IsPrimitiveRoot U z := ⟨(coe_pow _).mpr ((ur _).mpr dvd_rfl),
    fun i hi => (ur i).mp ((coe_pow i).mp hi)⟩
  have card : Nat.card (rootsOfUnity M K)=M := by
    obtain ⟨g,hg⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K M
    exact hg.card_rootsOfUnity
  have trU : fieldTrace U=(-3:ZMod p) := f.injective ((map_fieldTrace U).trans trace)
  rw [←trU,trace_fibre_card n U asym,power_fibre_card,card,←prim.eq_orderOf]
  change (if M.gcd n∣M/z then _ else _) = _
  unfold coindex
  change _ = if (groupSize p).gcd n∣groupSize p/z then _ else 0
  rw [size]

theorem all_source_iff {p : ℕ} [hp : Fact p.Prime] (large : 11<p) {n : ℕ} (pos : 0<n) :
    Nat.card {x : ZMod p // D n x=(-3)}=n ↔ n∣coindex p := by
  have dm : coindex p∣groupSize p := Nat.div_dvd_of_dvd
    (coindex_torus_data (by omega : p≠5) (by omega : p≠7) (by omega : p≠11)).1
  rw [source_card large]
  constructor
  · split
    · rename_i dv
      intro eq
      exact eq ▸ dv
    · omega
  · intro dv
    rw [Nat.gcd_eq_right (dv.trans dm),if_pos dv]

#print axioms source_card
#print axioms all_source_iff
end Arxiv.«2211.10788».HosoyaCoindexFibres
