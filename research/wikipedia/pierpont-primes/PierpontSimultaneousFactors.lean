import PierpontProgressionFactors

/-! Independent shifts in both exponent coordinates and simultaneous distinct factor assignments. -/
namespace PierpontPrime.FactorWindows
open Finset

theorem two_periods {m a b u v : ℕ} (cop : Nat.Coprime 6 m)
    (hu : m.totient ∣ u) (hv : m.totient ∣ v) :
    value (a+u) (b+v) ≡ value a b [MOD m] := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  have h2 : Nat.Coprime 2 m := cop.of_dvd_left (by decide)
  have h3 : Nat.Coprime 3 m := cop.of_dvd_left (by decide)
  have e := (Nat.ModEq.pow_totient h2).pow x
  have f := (Nat.ModEq.pow_totient h3).pow y
  rw [← pow_mul,one_pow] at e f
  have g := ((e.mul_left (2^a)).mul (f.mul_left (3^b))).add_right 1
  simpa only [value,pow_add,mul_one] using g

theorem simultaneous_factors (a b : ℕ → ℕ) (B D : ℕ) (hd : 0<D) (h : ℕ) :
    ∃ (n L : ℕ) (q : ℕ → ℕ), D ∣ n ∧ 0<L ∧ D ∣ L ∧
      ∀ i < h, B < q i ∧ (q i).Prime ∧ (∀ j < i, q j<q i) ∧
        ∀ u v : ℕ, q i ∣ value (a i+1+n+L*u) (b i+1+n+L*v) := by
  induction h with
  | zero => exact ⟨0,D,fun _ => 0,dvd_zero _,hd,dvd_rfl,by simp⟩
  | succ h ih =>
    obtain ⟨n,L,q,dn,lp,dl,old⟩ := ih
    let bound := max B ((range h).sup q)
    obtain ⟨t,p,_,lt',above,pr,cop,dv⟩ :=
      fresh_in_progression (a h+n) (b h+n) L bound lp
    obtain ⟨k,rfl⟩ := lt'
    let q' (i : ℕ) := if i=h then p else q i
    have pp := Nat.totient_pos.mpr pr.pos
    refine ⟨n+L*k,L*p.totient,q',dvd_add dn (dvd_mul_of_dvd_left dl _),
      Nat.mul_pos lp pp,dvd_mul_of_dvd_left dl _,?_⟩
    intro i hi
    by_cases eq : i=h
    · subst i
      simp only [q',if_pos rfl]
      refine ⟨lt_of_le_of_lt (le_max_left ..) above,pr,?_,?_⟩
      · intro j hj
        rw [if_neg (by omega)]
        exact lt_of_le_of_lt ((le_sup (f:=q) (mem_range.mpr hj)).trans (le_max_right ..)) above
      · intro u v
        have e := two_periods (a:=a h+n+1+L*k) (b:=b h+n+1+L*k) cop
          (dvd_mul_of_dvd_left (dvd_mul_left p.totient L) u)
          (dvd_mul_of_dvd_left (dvd_mul_left p.totient L) v)
        have z := (e.dvd_iff (dvd_refl p)).mpr dv
        convert z using 1 <;> congr 2 <;> omega
    · have lt : i < h := by omega
      obtain ⟨big,prime,mono,persists⟩ := old i lt
      simp only [q',if_neg eq]
      refine ⟨big,prime,?_,?_⟩
      · intro j hj
        rw [if_neg (by omega)]
        exact mono j hj
      · intro u v
        simpa only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using persists (k+p.totient*u) (k+p.totient*v)

#print axioms PierpontPrime.FactorWindows.two_periods
#print axioms PierpontPrime.FactorWindows.simultaneous_factors

end PierpontPrime.FactorWindows
