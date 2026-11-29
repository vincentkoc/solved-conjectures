import Green33FifthMarginTolerance

/-! Eight regular dimension classes give a contradiction from a single
upper-level bit. The fifth-power singular class has a separate exact argument. -/
namespace Green33TopOrders
open Green33CrossDilation

structure Test where
  constant : ℤ
  bit : ℤ
  mean : ℤ
  mixed : ℤ
  energy : ℤ
deriving DecidableEq

def test (j:Fin 15):Test:=
  if j.val=0 then ⟨0,-4,5,0,1⟩ else if j.val=12 then ⟨-4,4,5,0,1⟩ else
    if j.val=2 ∨ j.val=3 ∨ j.val=9 then ⟨3,-3,-1,1,0⟩ else ⟨0,3,0,-1,0⟩

def regularTest (j:Fin 15):Bool:=decide (j.val%3≠1 ∧ j.val%5≠1)
def bitResidue (j:Fin 15) (x:Fin 2):ZMod 5:=
  let k:ZMod 5:=j.val
  2*k^3-2*(k-1)*((2*j.val%3:ℕ)+3*(x.val:ZMod 5))

private theorem small_cost : ∀ (j:Fin 15) (x:Fin 2) (n:Fin 12), regularTest j=true →
    let t:=test j
    t.constant+t.bit*x.val+(t.mean+t.mixed*x.val)*n.val≤t.energy*(n.val:ℤ)^2+
      (if (n.val:ZMod 5)=bitResidue j x then 0 else 6) :=by decide

private theorem coeff (j:Fin 15) (x:Fin 2):
    let t:=test j
    (t.energy=1 ∧ t.constant+t.bit*x.val≤0 ∧ t.mean+t.mixed*x.val≤5) ∨
    (t.energy=0 ∧ ((t.constant+t.bit*x.val=0 ∧ t.mean+t.mixed*x.val=0) ∨
                    (t.constant+t.bit*x.val=3 ∧ t.mean+t.mixed*x.val= -1))) := by
  revert j x;decide

theorem moore_cost (j:Fin 15) (x:Fin 2) (n:ℕ) (ok:regularTest j=true) :
    let t:=test j
    t.constant+t.bit*x.val+(t.mean+t.mixed*x.val)*n≤t.energy*(n:ℤ)^2+
      (if (n:ZMod 5)=bitResidue j x then 0 else 6) :=by
  by_cases sm:n<12
  · exact small_cost j x ⟨n,sm⟩ ok
  have nn:12≤(n:ℤ):=by exact_mod_cast (show 12≤n by omega)
  obtain ⟨e,c,m⟩|⟨e,h⟩:=coeff j x
  · have v:=mul_le_mul_of_nonneg_right m (show 0≤(n:ℤ) by omega)
    dsimp only;rw [e];split_ifs <;> nlinarith only [v,c,nn,mul_nonneg (show 0≤(n:ℤ)-5 by omega) (show 0≤(n:ℤ) by omega)]
  · dsimp only;rw [e];rcases h with ⟨c,m⟩|⟨c,m⟩ <;> rw [c,m] <;> split_ifs <;> nlinarith only [nn]

set_option maxHeartbeats 1500000 in
theorem test_contradiction (j:Fin 15) (ok:regularTest j=true) (Q N S M V B:ℝ) (qp:0<Q):
    let p:=density (2*j.val%3)
    let δ:=Q/1000000
    let t:=test j
    |N-p*Q|≤δ → |S-2*Q|≤δ → |M-2*p*Q|≤δ → V≤6*Q → B≤δ →
    t.constant*Q+t.bit*N+t.mean*S+t.mixed*M≤t.energy*V+6*B → False := by
  dsimp only
  intro h1 h2 h3 ee bb all
  obtain ⟨a,b⟩:=abs_le.mp h1
  obtain ⟨c,d⟩:=abs_le.mp h2
  obtain ⟨e,f⟩:=abs_le.mp h3
  clear h1 h2 h3
  fin_cases j <;> norm_num [regularTest,test,density] at * <;> linarith

#print axioms moore_cost
#print axioms test_contradiction
end Green33TopOrders
