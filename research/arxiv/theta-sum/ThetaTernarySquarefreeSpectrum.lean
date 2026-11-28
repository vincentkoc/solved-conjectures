import ThetaTernaryPrimeFactors

/-! The finite normalized Jacobi sum of a primitive squarefree character. -/
namespace Arxiv.«2501.03234».ThetaTernarySquarefreeSpectrum
open Finset DirichletCharacter ThetaUnitJacobiKernels
noncomputable section
variable {a b : ℕ} [NeZero a] [NeZero b]

private def left (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) : DirichletCharacter ℂ a where
  toFun x := χ ((ZMod.chineseRemainder h).symm (x,1))
  map_one' := by change χ ((ZMod.chineseRemainder h).symm 1)=1;simp
  map_mul' x y := by
    rw [show ((x*y,1):ZMod a × ZMod b)=(x,1)*(y,1) by simp, map_mul,map_mul]
  map_nonunit' x hx := χ.map_nonunit (fun hh => hx (Prod.isUnit_iff.mp (by
    simpa using hh.map (ZMod.chineseRemainder h).toRingHom)).1)

private def right (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) : DirichletCharacter ℂ b where
  toFun x := χ ((ZMod.chineseRemainder h).symm (1,x))
  map_one' := by change χ ((ZMod.chineseRemainder h).symm 1)=1;simp
  map_mul' x y := by
    rw [show ((1,x*y):ZMod a × ZMod b)=(1,x)*(1,y) by simp, map_mul,map_mul]
  map_nonunit' x hx := χ.map_nonunit (fun hh => hx (Prod.isUnit_iff.mp (by
    simpa using hh.map (ZMod.chineseRemainder h).toRingHom)).2)

omit [NeZero a] [NeZero b] in
private theorem values (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) (z : ZMod (a*b)) :
    χ z=left h χ ((ZMod.chineseRemainder h z).1)*right h χ ((ZMod.chineseRemainder h z).2) := by
  let e := ZMod.chineseRemainder h
  change χ z=χ (e.symm ((e z).1,1))*χ (e.symm (1,(e z).2))
  rw [←map_mul,←map_mul,show (((e z).1,1):ZMod a × ZMod b)*(1,(e z).2)=e z by ext <;> simp,
    e.symm_apply_apply]

private theorem split_value (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    mean (ZMod (a*b)) χ=mean (ZMod a) (left h χ)*mean (ZMod b) (right h χ) := by
  let e := ZMod.chineseRemainder h
  let f (z : ZMod a × ZMod b) := left h χ z.1*right h χ z.2
  rw [show (⇑χ)=f ∘ e from funext (values h χ),equiv e f]
  exact ThetaUnitJacobiKernels.prod _ _

private theorem primitive (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) (hp : χ.IsPrimitive) :
    (left h χ).IsPrimitive ∧ (right h χ).IsPrimitive := by
  let l := left h χ
  let r := right h χ
  have heq : χ=changeLevel (dvd_mul_right a b) l*changeLevel (dvd_mul_left b a) r := by
    apply MulChar.ext
    intro u
    rw [MulChar.mul_apply,changeLevel_eq_cast_of_dvd,changeLevel_eq_cast_of_dvd,values h χ]
    congr 1
    · apply congrArg l
      rw [←ZMod.natCast_zmod_val (u:ZMod (a*b))]
      simp only [map_natCast,Prod.fst_natCast,ZMod.cast_natCast (dvd_mul_right a b)]
    · apply congrArg r
      rw [←ZMod.natCast_zmod_val (u:ZMod (a*b))]
      simp only [map_natCast,Prod.snd_natCast,ZMod.cast_natCast (dvd_mul_left b a)]
  have hd := conductor_mul_dvd_lcm_conductor (changeLevel (dvd_mul_right a b) l)
    (changeLevel (dvd_mul_left b a) r)
  rw [←heq,show χ.conductor=a*b from hp,conductor_changeLevel,conductor_changeLevel] at hd
  have hl := Nat.le_of_dvd (NeZero.pos a) l.conductor_dvd_level
  have hr := Nat.le_of_dvd (NeZero.pos b) r.conductor_dvd_level
  have H := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero l.conductor_ne_zero) (Nat.pos_of_ne_zero r.conductor_ne_zero))
    (hd.trans (Nat.lcm_dvd_mul _ _))
  constructor
  · apply le_antisymm hl
    by_contra! hn
    exact (not_lt_of_ge H) ((Nat.mul_le_mul_left _ hr).trans_lt (Nat.mul_lt_mul_of_pos_right hn (NeZero.pos b)))
  · apply le_antisymm hr
    by_contra! hn
    exact (not_lt_of_ge H) ((Nat.mul_le_mul_right _ hl).trans_lt (Nat.mul_lt_mul_of_pos_left hn (NeZero.pos a)))

/-- At a squarefree conductor each nontrivial primitive local component contributes
one inverse factor. The empty product at level one is one. -/
theorem value (n : ℕ) : ∀ [NeZero n], Squarefree n → ∀ χ : DirichletCharacter ℂ n, χ.IsPrimitive →
    mean (ZMod n) χ=∏ p∈n.primeFactors,(1/((p:ℂ)^2-3*p+3)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro inst hs χ hc
    by_cases hn : n=1
    · subst n
      rw [level_one χ,Nat.primeFactors_one,prod_empty]
      have h1 : ((1:DirichletCharacter ℂ 1):ZMod 1 → ℂ)=fun _ => 1 := by
        funext x
        rw [Subsingleton.elim x 1,map_one]
      rw [h1,ThetaUnitJacobiKernels.one]
    · let p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨b,hb⟩ := Nat.minFac_dvd n
      change n=p*b at hb
      have hbpos : 0<b := by by_contra! hz; have := NeZero.ne n; simp_all
      have hbn : b<n := by rw [hb];nlinarith only [hp.one_lt,hbpos,Nat.mul_le_mul_right b (show 2≤p from hp.two_le)]
      have hbS : Squarefree b := hs.squarefree_of_dvd (by rw [hb];exact dvd_mul_left b p)
      have step (N : ℕ) [NeZero N] (E : N=p*b) (v : DirichletCharacter ℂ N) (vP : v.IsPrimitive)
          (hN : Squarefree N) : mean (ZMod N) v=∏ l∈N.primeFactors,1/((l:ℂ)^2-3*l+3) := by
        subst N
        let : NeZero b := ⟨hbpos.ne'⟩
        have hpb := Nat.coprime_of_squarefree_mul hN
        have ⟨h1,h2⟩ := primitive hpb v vP
        have hne : left hpb v≠1 := by
          intro he
          change (left hpb v).conductor=p at h1
          rw [he,conductor_one] at h1
          exact hp.ne_one h1.symm
        rw [split_value hpb v,ThetaTernaryPrimeFactors.prime p _ hne,@ih b hbn ‹NeZero b› hbS _ h2,
          hpb.primeFactors_mul,hp.primeFactors,Finset.prod_union]
        · simp
        · simpa only [Finset.disjoint_singleton_left] using
            (show p∉b.primeFactors from fun hh => hp.coprime_iff_not_dvd.mp hpb (Nat.dvd_of_mem_primeFactors hh))
      exact step n hb χ hc hs

#print axioms value
end
end Arxiv.«2501.03234».ThetaTernarySquarefreeSpectrum
