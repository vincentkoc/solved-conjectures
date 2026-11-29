import Erdos722FixedConjugacyLevels

/-! # Removing one unit of mass at fixed odd-axis count -/
namespace Erdos722.ConjugacyMultiplicity
noncomputable section

def oddAxes (p : Partition) :=
  (p.relation+p.minimum)%2+(p.relation+p.minimum+p.middleGap)%2+
    (p.relation+p.minimum+p.middleGap+p.upperGap)%2

abbrev Bits := Fin 2 × Fin 2 × Fin 2 × Fin 2

def bits (p : Partition) : Bits :=
  (Fin.ofNat 2 p.minimum,Fin.ofNat 2 p.middleGap,Fin.ofNat 2 p.upperGap,Fin.ofNat 2 p.relation)

def digits (b : Bits) : Partition := ⟨b.1.val,b.2.1.val,b.2.2.1.val,b.2.2.2.val⟩
def halves (p : Partition) : Partition := ⟨p.minimum/2,p.middleGap/2,p.upperGap/2,p.relation/2⟩
def join (b : Bits) (h : Partition) : Partition :=
  ⟨2*h.minimum+b.1.val,2*h.middleGap+b.2.1.val,2*h.upperGap+b.2.2.1.val,2*h.relation+b.2.2.2.val⟩

theorem join_back (p : Partition) : join (bits p) (halves p)=p := by
  rcases p with ⟨u,v,w,z⟩
  dsimp [join,bits,halves,Fin.ofNat]
  congr 1 <;> omega

theorem split_join (b : Bits) (h : Partition) : bits (join b h)=b ∧ halves (join b h)=h := by
  rcases b with ⟨a,b,c,d⟩
  rcases h with ⟨u,v,w,z⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  constructor
  · ext <;> dsimp [bits,join,Fin.ofNat] <;> omega
  · dsimp [join,halves];congr 1 <;> omega

theorem join_mass (b : Bits) (h : Partition) : mass (join b h)=2*mass h+mass (digits b) := by
  dsimp [mass,join,digits];omega

theorem join_odd (b : Bits) (h : Partition) : oddAxes (join b h)=oddAxes (digits b) := by
  dsimp [oddAxes,join,digits];omega

def patternId (b : Bits) : Fin 16 :=
  ⟨b.1.val+2*b.2.1.val+4*b.2.2.1.val+8*b.2.2.2.val,by
    have := b.1.isLt;have := b.2.1.isLt;have := b.2.2.1.isLt;have := b.2.2.2.isLt;omega⟩

/-- Match each odd-axis level separately to distinct cheaper patterns of the opposite parity. -/
def partner (b : Bits) : Bits :=
  (![(0,0,0,0),(0,0,0,0),(0,0,1,0),(1,0,1,0),(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,0,1),(0,1,0,0),(0,0,0,0),(0,0,1,1),(0,1,0,1),(0,1,1,0),(1,1,1,0),(1,1,0,0),(1,0,0,1)] : Fin 16 → Bits) (patternId b)

theorem partner_mass : ∀ b : Bits,0<oddAxes (digits b) →
    mass (digits (partner b))+1+2*((mass (digits b)-(mass (digits (partner b))+1))/2)=mass (digits b) := by decide

theorem partner_separates : ∀ a b : Bits,0<oddAxes (digits a) →
    oddAxes (digits a)=oddAxes (digits b) → partner a=partner b → a=b := by decide

def liftUpper (p : Partition) (n : ℕ) : Partition := {p with upperGap:=p.upperGap+n}

def surplus (b : Bits) := (mass (digits b)-(mass (digits (partner b))+1))/2

def lowerOdd (p : Partition) := join (partner (bits p)) (liftUpper (halves p) (surplus (bits p)))

theorem odd_bits (p : Partition) : oddAxes p=oddAxes (digits (bits p)) := by
  exact (congrArg oddAxes (join_back p)).symm.trans (join_odd ..)

theorem lowerOdd_mass (p : Partition) (pos : 0<oddAxes p) : mass (lowerOdd p)+1=mass p := by
  have h := partner_mass (bits p) ((odd_bits p) ▸ pos)
  have orig := (join_mass (bits p) (halves p))
  rw [join_back] at orig
  rw [lowerOdd,join_mass]
  have lift (v : Partition) (j : ℕ) : mass (liftUpper v j)=mass v+j := by dsimp [mass,liftUpper];omega
  rw [lift]
  dsimp only [surplus]
  omega

theorem lowerOdd_inj {p q : Partition} (pos : 0<oddAxes p) (same : oddAxes p=oddAxes q)
    (eq : lowerOdd p=lowerOdd q) : p=q := by
  have hbits := congrArg bits eq
  change bits (join _ _)=bits (join _ _) at hbits
  rw [(split_join ..).1,(split_join ..).1] at hbits
  have b := partner_separates _ _ ((odd_bits p) ▸ pos) (((odd_bits p).symm.trans same).trans (odd_bits q)) hbits
  have hh := congrArg halves eq
  change halves (join _ _)=halves (join _ _) at hh
  rw [(split_join ..).2,(split_join ..).2,b] at hh
  have cancel (x y : Partition) (n : ℕ) (e : liftUpper x n=liftUpper y n) : x=y := by
    rcases x with ⟨a,b,c,d⟩;rcases y with ⟨i,j,k,l⟩
    simpa [liftUpper] using e
  exact (join_back p).symm.trans ((congrArg₂ join b (cancel _ _ _ hh)).trans (join_back q))

#print axioms lowerOdd_mass
#print axioms lowerOdd_inj
end
end Erdos722.ConjugacyMultiplicity
