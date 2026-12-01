import HosoyaCoindexSourceRoots
import HosoyaPrimeIndexOrderCriterion

/-! The source and target orders use the same finite torus at every prime above eleven. -/
namespace Arxiv.«2211.10788».JointCoindexLaw
open DicksonDivisors DicksonDivisors.PrimeFieldTrace HosoyaCoindexFibres AlmostPrimeSupport
noncomputable section

def targetIndex (p : ℕ) [Fact p.Prime] := groupSize p / targetOrder p

theorem target_coordinates {p : ℕ} [Fact p.Prime] (large : 11<p) :
    ∃ (b : Bool) (v : rootsOfUnity (torusSize p b) (AlgebraicClosure (ZMod p))),
      groupSize p=torusSize p b ∧ fieldTrace v=27/11 ∧ v.val.val≠v.val.val⁻¹ ∧
      orderOf v=targetOrder p := by
  have h5 : p≠5 := by omega
  have h7 : p≠7 := by omega
  have h11 : p≠11 := by omega
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have hp : p.Prime := Fact.out
  have num {q : ℕ} (hq : q.Prime) (ne : p≠q) : (q:K)≠0 := by
    exact (CharP.cast_eq_zero_iff K p q).not.mpr (fun e => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp e))
  have n5 : (5:K)≠0 := by exact_mod_cast num (q:=5) (by decide) h5
  have n7 : (7:K)≠0 := by exact_mod_cast num (q:=7) (by decide) h7
  have n11 : (11:K)≠0 := by exact_mod_cast num (q:=11) (by decide) h11
  obtain ⟨u,hu,eu⟩ := lift_trace (f (-3))
  obtain ⟨b,hb⟩ : ∃ b : Bool,u^p=orient b u := by
    rcases trace_orientation hu eu with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let t : K := (7*u+24)/11
  have src : u+u⁻¹=-3 := by simpa only [map_neg,map_ofNat] using eu
  have prod : (7*u+24)*(7*u⁻¹+24)=11^2 := by
    linear_combination 168*src + 49*(mul_inv_cancel₀ hu)
  have pair : t*((7*u⁻¹+24)/11)=1 := by
    dsimp [t]; rw [div_mul_div_comm,div_eq_one_iff_eq (mul_ne_zero n11 n11)]; simpa [sq] using prod
  have tinv : t⁻¹=(7*u⁻¹+24)/11 := inv_eq_of_mul_eq_one_right pair
  have ht : t≠0 := by intro eq; simp [eq] at pair
  have et : tr t = f (27/11) := by
    change t+t⁻¹=_
    rw [tinv,map_div₀,map_ofNat,map_ofNat]
    change (7*u+24)/11+(7*u⁻¹+24)/11=27/11
    rw [←add_div,div_left_inj' n11]
    linear_combination 7*src
  have distinct : t ≠ t⁻¹ := by
    intro h
    rw [tinv] at h
    have ueq : u=u⁻¹ := by
      change (7*u+24)/11=(7*u⁻¹+24)/11 at h
      simpa [n11,n7] using h
    have u2 : u^2=1 := by calc u^2=u*u⁻¹ := by rw [sq,←ueq]
                           _=1 := mul_inv_cancel₀ hu
    rcases sq_eq_one_iff.mp u2 with hu1|hu1
    · rw [hu1] at src; norm_num at src; exact n5 (by linear_combination src)
    · rw [hu1] at src; norm_num at src
      exact one_ne_zero (by linear_combination src)
  have ft : t^p=orient b t := by
    change frobenius K p t=_
    simp only [t,map_div₀,map_add,map_mul,map_ofNat,frobenius_def,hb]
    cases b <;> simp [orient,tinv,t]
  let M := torusSize p b
  let z := fibonacciStepRank p 1
  have ur (n : ℕ) : u^n=1 ↔ z∣n := by
    rw [←trace_two (pow_ne_zero n hu),←D_lift hu,eu,←map_D,←(map_ofNat f 2),f.injective.eq_iff]
    exact base_two h5 n
  have size : (if z ∣ p-1 then p-1 else p+1)=M := by
    cases b with
    | false =>
      have div : z∣p-1 := (ur _).mp ((in_torus hp.pos false hu).mpr hb)
      rw [if_pos div]; rfl
    | true =>
      apply if_neg
      intro div
      have eq := (in_torus hp.pos false hu).mp ((ur _).mpr div)
      have same : u=u⁻¹ := eq.symm.trans hb
      exact distinct (by rw [tinv,←same])
  let v : rootsOfUnity M K := ⟨Units.mk0 t ht,
    (mem_rootsOfUnity' _ _).mpr ((in_torus hp.pos b ht).mpr ft)⟩
  have same (k : ℕ) : v^k=1 ↔ t^k=1 := by
    rw [←(rootsOfUnity.coe_injective (n:=M) (M:=K)).eq_iff]
    rfl
  have ord : orderOf v=orderOf t := Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.mpr ((same _).mpr (pow_orderOf_eq_one t)))
    (orderOf_dvd_iff_pow_eq_one.mpr ((same _).mp (pow_orderOf_eq_one v)))
  exact ⟨b,v,size,f.injective ((map_fieldTrace v).trans et),distinct,
    ord.trans (traceOrder_eq_lift ht et).symm⟩

theorem order_divisors {p : ℕ} [Fact p.Prime] (large : 11<p) :
    targetOrder p∣groupSize p ∧ fibonacciStepRank p 1∣groupSize p := by
  obtain ⟨b,v,size,_,_,ord⟩ := target_coordinates large
  constructor
  · rw [←ord,size]
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Subtype.ext
    exact v.property
  · exact (coindex_torus_data (by omega : p≠5) (by omega : p≠7) (by omega : p≠11)).1

theorem group_positive {p : ℕ} [Fact p.Prime] (large : 11<p) : 0<groupSize p := by
  unfold groupSize
  split <;> omega

theorem target_index_pos {p : ℕ} [Fact p.Prime] (large : 11<p) : 0<targetIndex p :=
  Nat.div_pos (Nat.le_of_dvd (group_positive large) (order_divisors large).1) (traceOrder_pos _)

#print axioms target_coordinates
#print axioms order_divisors
#print axioms target_index_pos
end
end Arxiv.«2211.10788».JointCoindexLaw
