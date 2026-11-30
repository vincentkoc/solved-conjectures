import Green17BooleanPolynomialFaces

/-! # The Boolean-grid polynomial support bound -/

namespace Green17BooleanGridWeight

open Finset MvPolynomial Green17BooleanPolynomialFaces

variable {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}

noncomputable def value (p : MvPolynomial (Fin n) R) (b : Fin n → Bool) : R :=
  eval (fun i => if b i then 1 else 0) p

noncomputable def hit (p : MvPolynomial (Fin n) R) (b : Fin n → Bool) : ℕ := if value p b=0 then 0 else 1

noncomputable def weight (p : MvPolynomial (Fin n) R) := ∑ b, hit p b

omit [DecidableEq R] in
theorem value_add (p q : MvPolynomial (Fin n) R) (b : Fin n → Bool) :
    value (p+q) b=value p b+value q b := map_add ..

omit [DecidableEq R] in
theorem value_face (p : MvPolynomial (Fin (n+1)) R) (b : Fin n → Bool) (s : Bool) :
    value p (Fin.cons s b)=value (if s then low p+jump p else low p) b := by
  cases s
  · change eval _ p=eval _ (low p)
    rw [low_eval]
    apply congrArg (fun f : Fin (n+1) → R => eval f p)
    funext i
    induction i using Fin.cases <;> rfl
  · change eval _ p=eval _ (low p+jump p)
    rw [high_eval]
    apply congrArg (fun f : Fin (n+1) → R => eval f p)
    funext i
    induction i using Fin.cases <;> rfl

theorem weight_faces (p : MvPolynomial (Fin (n+1)) R) :
    weight p=weight (low p)+weight (low p+jump p) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  calc
    _ = ∑ z, hit p (e z) := (e.sum_comp (hit p)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp [weight,e,Fin.consEquiv,hit,value_face,add_comm]

theorem jump_weight (p : MvPolynomial (Fin (n+1)) R) : weight (jump p) ≤ weight p := by
  rw [weight_faces,weight,weight,weight,←sum_add_distrib]
  apply sum_le_sum
  intro b _
  simp only [hit,value_add]
  split_ifs <;> first | omega | simp_all

theorem zero_at {p : MvPolynomial (Fin n) R} (h : weight p=0) (b : Fin n → Bool) :
    value p b=0 := by
  by_contra hn
  have le : hit p b ≤ weight p := single_le_sum (f:=hit p) (fun _ _ => Nat.zero_le _) (mem_univ b)
  simp [h,hit,hn] at le

/-- The Boolean Alon–Füredi bound in multiplication form, including dimensions below the degree. -/
theorem lower (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d)
    (hp : 0 < weight p) : 2^n ≤ weight p*2^d := by
  induction n generalizing d with
  | zero =>
    exact Nat.mul_pos hp (by positivity : 0 < 2^d)
  | succ n ih =>
    by_cases hj : weight (jump p)=0
    · have eq : weight (low p+jump p)=weight (low p) := by
        apply sum_congr rfl
        intro b _
        simp [hit,value_add,zero_at hj]
      have hw := weight_faces p
      rw [eq] at hw
      have hl : 0 < weight (low p) := by omega
      have hh := ih (low p) d ((low_degree p).trans hd) hl
      rw [hw,add_mul,pow_succ]
      omega
    · cases d with
      | zero =>
        have jz := jump_zero (Nat.eq_zero_of_le_zero hd)
        simp [jz,weight,hit,value] at hj
      | succ d =>
        have h := ih (jump p) d (jump_degree hd) (Nat.pos_of_ne_zero hj)
        calc
          2^(n+1) = 2^n*2 := by ring
          _ ≤ (weight (jump p)*2^d)*2 := Nat.mul_le_mul_right _ h
          _ ≤ (weight p*2^d)*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (jump_weight p))
          _ = _ := by ring

end Green17BooleanGridWeight

#print axioms Green17BooleanGridWeight.value
#print axioms Green17BooleanGridWeight.hit
#print axioms Green17BooleanGridWeight.weight
#print axioms Green17BooleanGridWeight.value_add
#print axioms Green17BooleanGridWeight.value_face
#print axioms Green17BooleanGridWeight.weight_faces
#print axioms Green17BooleanGridWeight.jump_weight
#print axioms Green17BooleanGridWeight.zero_at
#print axioms Green17BooleanGridWeight.lower
