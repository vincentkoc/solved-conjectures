import SubprimeTwoRunDynamics

/-! The determinant condition for a two-run return and its affine dependence on each parameter. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

structure LinearPair where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

namespace LinearPair

def apply (L : LinearPair) (s : ℚ×ℚ) : ℚ×ℚ := (L.a*s.1+L.b*s.2,L.c*s.1+L.d*s.2)
def comp (L R : LinearPair) : LinearPair :=
  ⟨L.a*R.a+L.b*R.c,L.a*R.b+L.b*R.d,L.c*R.a+L.d*R.c,L.c*R.b+L.d*R.d⟩
def det (L : LinearPair) : ℚ := L.a*L.d-L.b*L.c

theorem comp_apply (L R : LinearPair) (s : ℚ×ℚ) :
    (L.comp R).apply s=L.apply (R.apply s) := by ext <;> simp [apply,comp] <;> ring

theorem det_comp (L R : LinearPair) : (L.comp R).det=L.det*R.det := by unfold comp det; ring

theorem fixed_condition (L : LinearPair) {s : ℚ×ℚ} (hs : s.1≠0) (h : L.apply s=s) :
    1-L.a-L.d+L.det=0 := by
  have h₁ : L.a*s.1+L.b*s.2=s.1 := congrArg Prod.fst h
  have h₂ : L.c*s.1+L.d*s.2=s.2 := congrArg Prod.snd h
  apply (mul_eq_zero.mp (show (1-L.a-L.d+L.det)*s.1=0 from ?_)).resolve_right hs
  unfold det
  linear_combination (L.d-1)*h₁-L.b*h₂

end LinearPair

def nodeMatrix (w : ℚ) : LinearPair := ⟨0,1,w,w⟩
def averageMatrix (t : ℚ) : LinearPair := ⟨(1+2*t)/3,(2-2*t)/3,(1-t)/3,(2+t)/3⟩

def block (t u v : ℚ) : LinearPair := (averageMatrix t).comp ((nodeMatrix v).comp (nodeMatrix u))

theorem block_apply (t u v : ℚ) (s : ℚ×ℚ) :
    (block t u v).apply s=average t (node v (node u s)) := by
  simp only [block,LinearPair.comp_apply]
  ext <;> simp [LinearPair.apply,nodeMatrix,averageMatrix,average,node] <;> ring

theorem block_det (t u v : ℚ) : (block t u v).det=t*u*v := by
  unfold block
  rw [LinearPair.det_comp,LinearPair.det_comp]
  unfold nodeMatrix averageMatrix LinearPair.det
  ring

def characteristic (t s p q u v : ℚ) : ℚ :=
  let L := (block s u v).comp (block t p q)
  1-L.a-L.d+t*s*p*q*u*v

theorem necessary {t s p q u v : ℚ} {X : ℚ×ℚ} (hx : X.1≠0)
    (h : ((block s u v).comp (block t p q)).apply X=X) : characteristic t s p q u v=0 := by
  have hh := LinearPair.fixed_condition _ hx h
  rw [LinearPair.det_comp,block_det,block_det] at hh
  unfold characteristic
  linear_combination hh

/-- In the surviving unbounded cross pattern the reciprocal parameter is fixed by the run length. -/
theorem exceptional_characteristic (t w : ℚ) :
    6*characteristic t (-1/2) w 1 1 (1/3)=t-15*w-t*w ∧
    6*characteristic t (-1/2) (1/3) 1 1 w=t-15*w-t*w := by
  constructor <;> unfold characteristic block averageMatrix nodeMatrix LinearPair.comp <;> ring

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.necessary
#print axioms Arxiv.«1207.5099».TwoRun.exceptional_characteristic
