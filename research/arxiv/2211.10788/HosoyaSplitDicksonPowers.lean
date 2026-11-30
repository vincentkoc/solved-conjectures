import HosoyaTracePowerFibres
import HosoyaSplitCoindexEquivalence

/-! Over a split prime field, a regular trace has a Dickson preimage exactly
when the corresponding multiplicative coordinate has a power preimage. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open DicksonDivisors DicksonDivisors.PrimeFieldTrace HosoyaSplitDensity PrimaryObstructions
noncomputable section

theorem split_trace_power {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (pos : 0<n)
    {v : ZMod p} (nv : v≠0) (asym : v≠v⁻¹) :
    (∃ x : ZMod p, D n x=tr v) ↔ ∃ y : ZMod p, y^n=v := by
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have vn : f v≠0 := (_root_.map_ne_zero f).mpr nv
  have va : f v≠(f v)⁻¹ := by rw [←map_inv₀];exact fun h => asym (f.injective h)
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨z,_,pow⟩ := lift_matching (b:=false) vn va (prime_field_fixed v)
      (show f (D n x)=tr (f v) by rw [hx];simp [tr])
    have eq : z.val.val^p=z.val.val := (in_torus hp.out.pos false z.val.ne_zero).mp
      ((mem_rootsOfUnity' _ _).mp z.property)
    obtain ⟨i,hi⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr eq)
    have image : f (i:ZMod p)=z.val.val := by simpa [f] using hi
    exact ⟨i,f.injective (by rw [map_pow,image,pow])⟩
  · rintro ⟨y,hy⟩
    have yn : y≠0 := by rintro rfl;rw [zero_pow pos.ne'] at hy;exact nv hy.symm
    exact ⟨tr y,by rw [D_lift yn,hy]⟩

theorem split_target_gcd {p n : ℕ} [hp : Fact p.Prime] (large : 11<p) (hn : 0<n) (nd : n∣p-1)
    (L : Logs p) : (∃ y : ZMod p,11*D n y=27) ↔ n∣(p-1).gcd L.b := by
  let v := (L.g:ZMod p)^L.b
  have nv : v≠0 := pow_ne_zero _ L.g.ne_zero
  have trace : tr v=27/11 := by
    change PrimaryObstructions.traceValue ((L.g:ZMod p)^L.b)=27/11
    rw [L.tgt];exact L.trace_coordinate large true
  have nz (r : ℕ) (hr : 0<r) (sm : r<p) : (r:ZMod p)≠0 :=
    (ZMod.natCast_eq_zero_iff ..).not.mpr (Nat.not_dvd_of_pos_of_lt hr sm)
  have e11 : (11:ZMod p)≠0 := by exact_mod_cast nz 11 (by decide) large
  have asym : v≠v⁻¹ := by
    intro same
    have sq : v^2=1 := by rw [pow_two];nth_rw 2 [same];exact mul_inv_cancel₀ nv
    rcases sq_eq_one_iff.mp sq with e|e
    · have five : (5:ZMod p)≠0 := by exact_mod_cast nz 5 (by decide) (by omega)
      rw [e] at trace;norm_num [tr] at trace;field_simp at trace;exact five (by linear_combination -trace)
    · have seven : (7:ZMod p)≠0 := by exact_mod_cast nz 7 (by decide) (by omega)
      rw [e] at trace;norm_num [tr] at trace;field_simp at trace;exact pow_ne_zero 2 seven (by linear_combination -trace)
  calc
    _ ↔ ∃ x : ZMod p,D n x=tr v := by
      apply exists_congr
      intro x
      rw [trace,eq_div_iff e11,mul_comm]
    _ ↔ ∃ y : ZMod p,y^n=v := split_trace_power n hn nv asym
    _ ↔ n∣L.b := L.power_test hn nd L.b
    _ ↔ _ := by simp [Nat.dvd_gcd_iff,nd]

#print axioms split_trace_power
#print axioms split_target_gcd
end
end Arxiv.«2211.10788».HosoyaCoindexFibres
