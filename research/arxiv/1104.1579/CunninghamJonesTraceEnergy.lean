import CunninghamJonesFactorAtOne

/-! The values at both ends of the real unit interval constrain the trace
of an expansive integral factor with small constant term. -/
namespace CunninghamChain
open Polynomial Real
open scoped Polynomial

private theorem card_le_sum {s : Multiset ℝ} (nn : ∀ y∈s,0≤y) (prod : 1 ≤ s.prod) : (s.card:ℝ) ≤ s.sum := by
  have aux (t : Multiset ℝ) (ht : ∀ y∈t,0≤y) : t.prod≤exp (t.sum-t.card) := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons y t ih =>
      have hl : y≤exp (y-1) := by linarith only [Real.add_one_le_exp (y-1)]
      have hh := ih (fun a ha => ht a (Multiset.mem_cons_of_mem ha))
      simp only [Multiset.prod_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add_one]
      rw [show y+t.sum-((t.card:ℝ)+1)=(y-1)+(t.sum-t.card) by ring,exp_add]
      exact mul_le_mul hl hh (Multiset.prod_nonneg (fun a ha => ht a (Multiset.mem_cons_of_mem ha))) (exp_pos _).le
  have h : exp 0 ≤ exp (s.sum-s.card) := (by simpa only [exp_zero] using prod.trans (aux s nn))
  linarith only [exp_le_exp.mp h]

private theorem energy (s : Multiset ℂ) (hr : ∀ z∈s,1≤‖z‖) :
    (s.map (fun z => ‖z‖^2)).sum ≤ (s.card:ℝ)+‖s.prod‖^2-1 ∧ 1≤‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    obtain ⟨h,hp⟩ := ih (fun x hx => hr x (Multiset.mem_cons_of_mem hx))
    have hz := hr z (Multiset.mem_cons_self ..)
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add_one,Multiset.prod_cons,norm_mul,mul_pow]
    exact ⟨by nlinarith only [h,mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hz (n:=2))) (sub_nonneg.mpr (one_le_pow₀ hp (n:=2)))],
      one_le_mul_of_one_le_of_one_le hz hp⟩

private theorem shift_energy (s : Multiset ℂ) (v : ℝ) (hv : v^2=1) :
    (s.map (fun z => ‖(v:ℂ)-z‖^2)).sum =
    (s.card:ℝ)+(s.map (fun z => ‖z‖^2)).sum-2*v*s.sum.re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have eq : ‖(v:ℂ)-z‖^2=1+‖z‖^2-2*v*z.re := by
      rw [Complex.sq_norm,Complex.sq_norm]
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub]
      nlinarith only [hv]
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add_one,Complex.add_re,eq,ih]
    ring

private theorem shift_product (s : Multiset ℂ) (v : ℝ) :
    (s.map (fun z => ‖(v:ℂ)-z‖^2)).prod=‖(s.map (fun z => (v:ℂ)-z)).prod‖^2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih,mul_pow]

theorem jones_factor_trace_energy {m j : ℕ} (hm : 2 ≤ m) {A : ℤ[X]} (ha : A.Monic)
    (dv : A∣jonesSumPolynomial m j) :
    2*|A.nextCoeff| ≤ (A.natDegree:ℤ)+(A.coeff 0)^2-1 := by
  let f := Int.castRingHom ℂ
  let G := A.map f
  have mon := ha.map f
  have roots (z : ℂ) (hz : z∈G.roots) := (jones_root_distance hm
    ((isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd f dv))).1
  have hd : G.roots.card=A.natDegree := (IsAlgClosed.splits G).natDegree_eq_card_roots.symm.trans (ha.natDegree_map _)
  have eng := (energy G.roots (fun z hz => (roots z hz).le)).1
  have cp := congrArg norm ((IsAlgClosed.splits G).coeff_zero_eq_prod_roots_of_monic mon)
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at cp
  have co : G.coeff 0=f (A.coeff 0) := coeff_map ..
  rw [hd,←cp,co] at eng
  simp only [f,Int.coe_castRingHom,Complex.norm_intCast,sq_abs] at eng
  have trace := congrArg Complex.re ((IsAlgClosed.splits G).nextCoeff_eq_neg_sum_roots_of_monic mon)
  have nx : G.nextCoeff=f A.nextCoeff := nextCoeff_map_of_leadingCoeff_ne_zero f (by simp [ha.leadingCoeff])
  rw [nx] at trace
  simp only [f,Int.coe_castRingHom,Complex.intCast_re,Complex.neg_re] at trace
  have side (v : ℤ) (vh : v=1 ∨ v= -1) : 2*(v:ℝ)*G.roots.sum.re≤(A.natDegree:ℝ)+(A.coeff 0:ℝ)^2-1 := by
    have sq : (v:ℝ)^2=1 := by rcases vh with rfl|rfl <;> norm_num
    have unit : ‖f v‖=1 := by rcases vh with rfl|rfl <;> simp [f]
    have ev : G.eval (f v)=f (A.eval v) := eval_map_apply ..
    have nz : A.eval v≠0 := by
      intro h
      have rr : G.IsRoot (f v) := by rw [IsRoot.def,ev,h,map_zero]
      have impossible := roots _ ((mem_roots (ha.map f).ne_zero).mpr rr)
      linarith only [unit,impossible]
    have lp : 1≤‖G.eval (f v)‖ := by
      rw [ev,show ‖f (A.eval v)‖=|((A.eval v:ℤ):ℝ)| by simp [f]]
      exact_mod_cast (Int.one_le_abs nz)
    let s := G.roots.map (fun z => ‖((v:ℝ):ℂ)-z‖^2)
    have hprod : 1 ≤ s.prod := by
      rw [show s.prod=_ from shift_product G.roots (v:ℝ)]
      have evp := (IsAlgClosed.splits G).eval_eq_prod_roots_of_monic mon (f v)
      rw [evp] at lp
      simpa only [f,Int.coe_castRingHom,Complex.ofReal_intCast] using one_le_pow₀ lp (n:=2)
    have h := card_le_sum (s:=s) (by intro y hy;obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hy; positivity) hprod
    dsimp only [s] at h
    rw [Multiset.card_map,hd,shift_energy G.roots _ sq,hd] at h
    linarith only [eng,h]
  have l := side 1 (Or.inl rfl)
  have r := side (-1) (Or.inr rfl)
  push_cast at l r
  have result : 2*|(A.nextCoeff:ℝ)|≤(A.natDegree:ℝ)+(A.coeff 0:ℝ)^2-1 := by
    rcases le_total (0:ℝ) (A.nextCoeff:ℝ) with h|h
    · rw [abs_of_nonneg h];linarith only [trace,r]
    · rw [abs_of_nonpos h];linarith only [trace,l]
  exact_mod_cast result

#print axioms jones_factor_trace_energy
end CunninghamChain
