import HosoyaSquareSumIndexSupport

/-! Prime progressions realizing the canonical two-square carrier, and strict
separation of unrestricted, two-square, and single-square index support. -/

namespace Arxiv.«2211.10788».SquareSumIndices

/-- One reduced residue class of prime multipliers works for the canonical
carrier attached to the phase of this divisor. -/
theorem canonical_prime_class {m r d s : ℕ} [NeZero m] (root : m∣lucasFibonacciSum (r+d*s))
    (ok : passes s (fibonacciStepRank m d)=true) :
    let e := fibonacciStepRank m d
    let g := s.gcd e
    let v := e/g
    let C := g*carrier g
    C∣g^2 ∧ NormSum C ∧ ∃ z : ℕ, z.Coprime (v*4) ∧
      ∀ p : ℕ, p.Prime → p ≡ z [MOD v*4] →
        p ≡ 1 [MOD 4] ∧ NormSum (C*p) ∧ m∣lucasFibonacciSum (r+d*(C*p)) := by
  let e := fibonacciStepRank m d
  let g := s.gcd e
  let v := e/g
  let K := carrier g
  have ep := (rank_bound m d).1
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ ep
  have vp : 0<v := Nat.div_pos (Nat.le_of_dvd ep (Nat.gcd_dvd_right ..)) gp
  have cu : (s/g).Coprime v := Nat.coprime_div_gcd_div_gcd gp
  change decide (K.Coprime v ∧ s/g ≡ K [MOD v.gcd 4])=true at ok
  obtain ⟨ck,phase⟩ := decide_eq_true_iff.mp ok
  obtain ⟨z,_,_,zs,product⟩ := split_prime_return vp cu ck phase 0
  have zv : z.Coprime v := (show (K*z).Coprime v from product.gcd_eq.trans cu.gcd_eq_one).of_dvd_left (dvd_mul_left z K)
  have z4 : z.Coprime 4 := zs.gcd_eq.trans (by decide)
  have norm := carrier_norm gp
  refine ⟨by simpa only [pow_two] using Nat.mul_dvd_mul_left g (carrier_dvd g),norm,z,zv.mul_right z4,?_⟩
  intro p hp eq
  have four := (eq.of_dvd (dvd_mul_left 4 v)).trans zs
  have pv := ((eq.of_dvd (dvd_mul_right v 4)).mul_left K).trans product
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,pe⟩ := Nat.Prime.sq_add_sq (p:=p) (by
    have rem : p%4=1 := four
    omega)
  obtain ⟨x,y,ce⟩ := norm
  have gv : g*v=e := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have gu : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  refine ⟨four,Nat.sq_add_sq_mul ce pe.symm,(upper_divisor_parameter_class root _).mpr ?_⟩
  simpa only [Nat.mul_assoc,gv,gu] using pv.mul_left' g

private theorem rank_three : fibonacciStepRank 3 1=4 := by
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨by decide,by decide⟩,?_⟩
  intro k hk
  interval_cases k <;> decide

private theorem rank_five : fibonacciStepRank 5 1=5 := by
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨by decide,by decide⟩,?_⟩
  intro k hk
  interval_cases k <;> decide

private theorem rank_nineteen : fibonacciStepRank 19 1=18 := by
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨by decide,by decide⟩,?_⟩
  intro k hk
  interval_cases k <;> decide

private theorem no_norm_of_residues {e s : ℕ} (ep : 0<e)
    (bad : ∀ a b : Fin e, ¬a.val^2+b.val^2 ≡ s [MOD e]) : ¬passes s e=true := by
  rw [passes_iff ep]
  rintro ⟨x,y,hit⟩
  exact bad ⟨x%e,Nat.mod_lt _ ep⟩ ⟨y%e,Nat.mod_lt _ ep⟩
    ((((Nat.mod_modEq x e).pow 2).add ((Nat.mod_modEq y e).pow 2)).trans hit)

/-- A dyadic obstruction and an inert-prime obstruction both occur on the
unshifted sequence at divisors that occur at unrestricted indices. -/
theorem strict_unrestricted :
    (3∣lucasFibonacciSum 3 ∧ ¬NormHit 3 0 1) ∧
    (19∣lucasFibonacciSum 12 ∧ ¬NormHit 19 0 1) := by
  have three : 3∣lucasFibonacciSum (0+1*3) := by decide
  have nineteen : 19∣lucasFibonacciSum (0+1*12) := by decide
  refine ⟨⟨three,?_⟩,nineteen,?_⟩
  · rw [norm_hit_at_root three,rank_three]
    exact no_norm_of_residues (by decide) (by decide +kernel)
  · rw [norm_hit_at_root nineteen,rank_nineteen]
    exact no_norm_of_residues (by decide) (by decide +kernel)

/-- Divisor five occurs at a sum of two squares but never at a square index. -/
theorem strict_squares : NormHit 5 0 1 ∧ ∀ x : ℕ, ¬5∣lucasFibonacciSum (x^2) := by
  have five : 5∣lucasFibonacciSum (0+1*2) := by decide
  refine ⟨⟨1,1,by decide⟩,?_⟩
  intro x hx
  have h := (upper_divisor_parameter_class five (x^2)).mp (by simpa using hx)
  rw [rank_five] at h
  change x^2%5=2 at h
  rw [Nat.pow_mod] at h
  have lt := Nat.mod_lt x (by decide : 0<5)
  exact (show ∀ a : Fin 5, ¬a.val^2%5=2 by decide) ⟨_,lt⟩ h

#print axioms canonical_prime_class
#print axioms strict_unrestricted
#print axioms strict_squares

end Arxiv.«2211.10788».SquareSumIndices
