import Erdos722OddAxisInjections

/-! # A common bound for the four parity-refined partition levels -/
namespace Erdos722.ConjugacyMultiplicity
noncomputable section

theorem even_gaps {p : Partition} (zero : oddAxes p=0) : p.middleGap%2=0 ∧ p.upperGap%2=0 := by
  dsimp [oddAxes] at zero
  omega

/-- Recoverable moves for the all-even axes. The last two moves use distinct weight-two targets. -/
def lowerEven (p : Partition) : Partition :=
  if 0<p.upperGap then {p with upperGap:=p.upperGap-1}
  else if 0<p.middleGap then {p with middleGap:=p.middleGap-1,upperGap:=1}
  else if 0<p.minimum then {p with minimum:=p.minimum-1,upperGap:=2}
  else {p with relation:=p.relation-1,middleGap:=1}

def restoreEven (q : Partition) : Partition :=
  if q.upperGap%2=1 then
    if q.middleGap%2=0 then {q with upperGap:=q.upperGap+1}
    else {q with middleGap:=q.middleGap+1,upperGap:=0}
  else if q.upperGap=2 then {q with minimum:=q.minimum+1,upperGap:=0}
  else {q with relation:=q.relation+1,middleGap:=0}

theorem lowerEven_spec (p : Partition) (pos : 0<mass p) (zero : oddAxes p=0) :
    mass (lowerEven p)+1=mass p ∧ restoreEven (lowerEven p)=p := by
  rcases p with ⟨u,v,w,z⟩
  obtain ⟨hv,hw⟩ := even_gaps zero
  dsimp at hv hw
  dsimp [mass] at pos
  by_cases a : 0<w
  · have t : (w-1)%2=1 := by omega
    simp [lowerEven,restoreEven,mass,a,t,hv];omega
  · have ha : w=0 := by omega
    subst w
    by_cases b : 0<v
    · have t : (v-1)%2=1 := by omega
      simp [lowerEven,restoreEven,mass,b,t];omega
    · have hb : v=0 := by omega
      subst v
      by_cases c : 0<u
      · simp [lowerEven,restoreEven,mass,c];omega
      · have hc : u=0 := by omega
        subst u
        simp [lowerEven,restoreEven,mass];omega

abbrev OddLevel (n j : ℕ) := {p : Partitions n // oddAxes p.1=j}

def removeUnit {n j : ℕ} (p : OddLevel (n+1) j) : Partitions n := by
  have orig := p.1.2
  by_cases zero : j=0
  · have h := (lowerEven_spec p.1.1 (by omega) (p.2.trans zero)).1
    exact ⟨lowerEven p.1.1,by omega⟩
  · have h := lowerOdd_mass p.1.1 (by rw [p.2];omega)
    exact ⟨lowerOdd p.1.1,by omega⟩

theorem removeUnit_injective (n j : ℕ) : Function.Injective (removeUnit (n:=n) (j:=j)) := by
  intro p q eq
  apply Subtype.ext
  apply Subtype.ext
  have e := congrArg Subtype.val eq
  by_cases zero : j=0
  · simp only [removeUnit,dif_pos zero] at e
    have inv (a : OddLevel (n+1) j) := (lowerEven_spec a.1.1 (by rw [a.1.2];omega) (a.2.trans zero)).2
    exact (inv p).symm.trans ((congrArg restoreEven e).trans (inv q))
  · simp only [removeUnit,dif_neg zero] at e
    exact lowerOdd_inj (by rw [p.2];omega) (p.2.trans q.2.symm) e

instance finitePartitions (n : ℕ) : Finite (Partitions n) := by
  let f (p : Partitions n) : Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1) := by
    have h := p.2
    dsimp [mass] at h
    exact (⟨p.1.minimum,by omega⟩,⟨p.1.middleGap,by omega⟩,⟨p.1.upperGap,by omega⟩,⟨p.1.relation,by omega⟩)
  apply Finite.of_injective f
  rintro ⟨⟨a,b,c,d⟩,h⟩ ⟨⟨i,j,k,l⟩,g⟩ eq
  simpa [f,Fin.ext_iff] using eq

def partitionCount (n : ℕ) := Nat.card (Partitions n)

theorem oddLevel_bound (n j : ℕ) : Nat.card (OddLevel (n+1) j)≤partitionCount n :=
  Nat.card_le_card_of_injective _ (removeUnit_injective n j)

theorem partitionCount_mono : Monotone partitionCount := by
  apply monotone_nat_of_le_succ
  intro n
  let pad (p : Partitions n) : Partitions (n+1) := ⟨liftUpper p.1 1,by
    have h := p.2;dsimp [mass,liftUpper] at h ⊢;omega⟩
  apply Nat.card_le_card_of_injective pad
  rintro ⟨⟨a,b,c,d⟩,h⟩ ⟨⟨i,j,k,l⟩,g⟩ eq
  simpa [pad,liftUpper] using eq

#print axioms removeUnit_injective
#print axioms oddLevel_bound
#print axioms partitionCount_mono
end
end Erdos722.ConjugacyMultiplicity
