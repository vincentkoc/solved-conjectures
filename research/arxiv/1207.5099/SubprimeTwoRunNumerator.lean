import SubprimeTwoRunReturn

/-! An integral numerator for the two-run characteristic at rational endpoints. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

structure Fraction where
  num : ℤ
  den : ℕ
deriving DecidableEq, Repr, Inhabited

def Fraction.value (r : Fraction) : ℚ := r.num/r.den

structure ZPair where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving Repr

def ZPair.comp (A B : ZPair) : ZPair :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩

def ZPair.scale (D : ℚ) (A : ZPair) : LinearPair := ⟨A.a/D,A.b/D,A.c/D,A.d/D⟩

theorem ZPair.scale_comp (A B : ZPair) (D E : ℚ) :
    (A.comp B).scale (D*E)=(A.scale D).comp (B.scale E) := by
  cases A; cases B
  simp [ZPair.scale,ZPair.comp,LinearPair.comp,div_eq_mul_inv]
  and_intros <;> ring

def nodeZ (p : Fraction) : ZPair := ⟨0,p.den,p.num,p.num⟩
def avgZ (t : Fraction) : ZPair :=
  ⟨(t.den:ℤ)+2*t.num,2*(t.den:ℤ)-2*t.num,(t.den:ℤ)-t.num,2*(t.den:ℤ)+t.num⟩
def blockZ (t p q : Fraction) : ZPair := (avgZ t).comp ((nodeZ q).comp (nodeZ p))
def scaleZ (t p q : Fraction) : ℤ := 3*(t.den:ℤ)*q.den*p.den

theorem blockZ_scale (t p q : Fraction) (ht : t.den≠0) (hp : p.den≠0) (hq : q.den≠0) :
    (blockZ t p q).scale (scaleZ t p q)=block t.value p.value q.value := by
  have hT : (t.den:ℚ)≠0 := by exact_mod_cast ht
  have hP : (p.den:ℚ)≠0 := by exact_mod_cast hp
  have hQ : (q.den:ℚ)≠0 := by exact_mod_cast hq
  have na (u : Fraction) (h : (u.den:ℚ)≠0) :
      (nodeZ u).scale u.den=nodeMatrix u.value := by
    simp [nodeZ,nodeMatrix,ZPair.scale,Fraction.value,h]
  have av : (avgZ t).scale (3*t.den)=averageMatrix t.value := by
    simp [avgZ,ZPair.scale,averageMatrix,Fraction.value]
    and_intros <;> field_simp
  unfold blockZ scaleZ block
  push_cast
  rw [mul_assoc,ZPair.scale_comp,ZPair.scale_comp,av,na p hP,na q hQ]

/-- Positive common denominator times the characteristic. -/
def numerator (t s p q u v : Fraction) : ℤ :=
  let L := (blockZ s u v).comp (blockZ t p q)
  scaleZ s u v*scaleZ t p q-L.a-L.d+9*t.num*s.num*p.num*q.num*u.num*v.num

theorem numerator_spec (t s p q u v : Fraction)
    (ht : t.den≠0) (hs : s.den≠0) (hp : p.den≠0) (hq : q.den≠0) (hu : u.den≠0) (hv : v.den≠0) :
    (numerator t s p q u v:ℚ)=(scaleZ s u v*scaleZ t p q:ℤ)*
      characteristic t.value s.value p.value q.value u.value v.value := by
  let A := (blockZ s u v).comp (blockZ t p q)
  let D := scaleZ s u v*scaleZ t p q
  have hD : (D:ℚ)≠0 := by
    have h (r : Fraction) (hr : r.den≠0) : (r.den:ℚ)≠0 := by exact_mod_cast hr
    dsimp [D,scaleZ]; push_cast; exact by
      have := h t ht; have := h s hs; have := h p hp; have := h q hq; have := h u hu; have := h v hv
      positivity
  have hA : A.scale D=(block s.value u.value v.value).comp (block t.value p.value q.value) := by
    dsimp [A,D]; push_cast
    rw [ZPair.scale_comp,blockZ_scale _ _ _ hs hu hv,blockZ_scale _ _ _ ht hp hq]
  unfold characteristic
  rw [← hA]
  change ((D-A.a-A.d+9*t.num*s.num*p.num*q.num*u.num*v.num:ℤ):ℚ)=
    (D:ℚ)*(1-(A.a:ℚ)/D-(A.d:ℚ)/D+t.value*s.value*p.value*q.value*u.value*v.value)
  push_cast
  have hlast : (D:ℚ)*(t.value*s.value*p.value*q.value*u.value*v.value)=
      9*t.num*s.num*p.num*q.num*u.num*v.num := by
    dsimp [D,scaleZ,Fraction.value]
    push_cast
    field_simp
    ring
  field_simp [hD] at hlast ⊢
  linear_combination hlast.symm

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.numerator_spec
