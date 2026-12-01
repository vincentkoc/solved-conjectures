import CunninghamJonesQuadraticResidueClasses

/-! Bounded modular arithmetic for independently checking concrete prime-degree certificates. -/
namespace CunninghamChain.JonesDegreeTests

def modPower (a M : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1%M
  | f+1,n =>
    let x := modPower a M f (n/2)
    (x*x*(if n%2=0 then 1 else a))%M

theorem modPower_correct (a M f n : ℕ) (small : n<2^f) :
    modPower a M f n=a^n%M := by
  induction f generalizing n with
  | zero => have : n=0 := by simpa using small
            simp [this,modPower]
  | succ f ih =>
    have half : n/2<2^f := by rw [pow_succ] at small;omega
    rw [modPower,ih _ half]
    have modEq := Nat.mod_modEq (a^(n/2)) M
    refine Eq.trans ((modEq.mul modEq).mul_right (if n%2=0 then 1 else a)) ?_
    by_cases even : n%2=0
    · simp only [even,if_pos,mul_one,←pow_add]
      rw [show n/2+n/2=n by omega]
    · simp only [even,if_false,←pow_add,←pow_succ]
      rw [show n/2+n/2+1=n by omega]

def smallPrime (n : ℕ) : Bool :=
  decide (2≤n) && (List.range (n.sqrt-1)).all (fun k => decide (n%(k+2)≠0))

theorem smallPrime_sound {n : ℕ} (h : smallPrime n) : n.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1,?_⟩
  intro k lo hi d
  have bad := h.2 (k-2) (by omega)
  rw [Nat.sub_add_cancel lo] at bad
  exact bad (Nat.mod_eq_zero_of_dvd d)

def rowCheck (q : ℕ) (L : List ℕ) : Bool :=
  decide (3≤q ∧ q<16384 ∧ goodResidue q) && smallPrime q && decide (L.prod=q-1) &&
    decide (modPower 2 q 14 (q-1)=1%q) &&
    L.all (fun r => smallPrime r && decide (modPower 2 q 14 ((q-1)/r)≠1%q))

theorem rowCheck_sound {q : ℕ} {L : List ℕ} (h : rowCheck q L) :
    3≤q ∧ q.Prime ∧ goodResidue q ∧ orderOf (2:ZMod q)=q-1 := by
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨lo,hi,good⟩,prime⟩,prod⟩,pow⟩,terms⟩ := h
  refine ⟨lo,smallPrime_sound prime,good,?_⟩
  have eq (n : ℕ) : (2:ZMod q)^n=1 ↔ (2^n)%q=1%q := by
    simpa only [Nat.ModEq,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (2^n) 1 q)
  have bd : q-1<2^14 := by norm_num;omega
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
    ((eq _).mpr (by rwa [modPower_correct _ _ _ _ bd] at pow))
  intro p pp dv same
  have mem : p∈L := by
    have divides : p∣L.prod := prod ▸ dv
    have allP : ∀ r∈L,r.Prime := fun r hr => smallPrime_sound (terms r hr).1
    clear terms prod
    induction L with
    | nil => exact (pp.not_dvd_one divides).elim
    | cons x xs ih =>
      rw [List.prod_cons] at divides
      rcases pp.dvd_mul.mp divides with dx|dt
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pp (allP x (by simp))).mp dx))
      · exact List.mem_cons_of_mem _ (ih dt (fun r hr => allP r (List.mem_cons_of_mem _ hr)))
  have bad := (terms p mem).2
  rw [modPower_correct _ _ _ _ ((Nat.div_le_self ..).trans_lt bd)] at bad
  exact bad ((eq _).mp same)


example : rowCheck 9941 [2,2,5,7,71]=true := by decide +kernel

#print axioms rowCheck_sound
end CunninghamChain.JonesDegreeTests
