import Erdos722ParityPartitionBound
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-! # Twelve simplex terms for the sharp multiplicity bound -/
namespace Erdos722.ConjugacyMultiplicity
open Equiv Finset
noncomputable section

abbrev Residues := Fin 2 × Fin 3 × Fin 2
def residueMass (r : Residues) := 3*r.1.val+2*r.2.1.val+3*r.2.2.val
def residue (p : Partition) : Residues := (Fin.ofNat 2 p.minimum,Fin.ofNat 3 p.middleGap,Fin.ofNat 2 p.relation)
def whole (p : Partition) : Fin 4 → ℕ := ![p.minimum/2,p.middleGap/3,p.upperGap/6,p.relation/2]
def Simplex (n : ℕ) := {f : Fin 4 → ℕ // ∑ i,f i=n}
def Bucket (n : ℕ) (r : Residues) := {_f : Simplex ((n-residueMass r)/6) // residueMass r≤n}

private theorem four_sum (f : Fin 4 → ℕ) : ∑ i,f i=f 0+f 1+f 2+f 3 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem decompose (p : Partition) : mass p=6*(∑ i,whole p i)+p.upperGap%6+residueMass (residue p) := by
  rw [four_sum]
  dsimp [mass,whole,residueMass,residue,Fin.ofNat]
  omega

def pack {n : ℕ} (p : Partitions n) : (r : Residues) × Bucket n r := by
  have eq := decompose p.1
  rw [p.2] at eq
  exact ⟨residue p.1,⟨whole p.1,by omega⟩,by omega⟩

def expand (n : ℕ) (r : Residues) (f : Fin 4 → ℕ) : Partition :=
  ⟨2*f 0+r.1.val,3*f 1+r.2.1.val,6*f 2+(n-residueMass r)%6,2*f 3+r.2.2.val⟩

theorem expand_mass (n : ℕ) (r : Residues) (q : Bucket n r) : mass (expand n r q.1.1)=n := by
  have h := q.1.2
  have cut := q.2
  rw [four_sum] at h
  dsimp only [mass,expand,residueMass] at *
  omega

private theorem split_residue (n : ℕ) (r : Residues) (f : Fin 4 → ℕ) : residue (expand n r f)=r := by
  rcases r with ⟨a,b,c⟩
  have one (n q : ℕ) (i : Fin (n+1)) : Fin.ofNat (n+1) ((n+1)*q+i.val)=i := by
    apply Fin.ext
    change ((n+1)*q+i.val)%(n+1)=i.val
    simp [Nat.add_mod,Nat.le_of_lt_succ i.isLt]
  exact Prod.ext (one 1 _ a) (Prod.ext (one 2 _ b) (one 1 _ c))

private theorem split_whole (n : ℕ) (r : Residues) (f : Fin 4 → ℕ) : whole (expand n r f)=f := by
  funext i
  have := r.1.isLt;have := r.2.1.isLt;have := r.2.2.isLt
  fin_cases i <;> dsimp [whole,expand] <;> omega

private theorem expand_back {n : ℕ} (p : Partitions n) : expand n (residue p.1) (whole p.1)=p.1 := by
  have eq := decompose p.1
  rw [p.2] at eq
  have mod : (n-residueMass (residue p.1))%6=p.1.upperGap%6 := by omega
  rcases p with ⟨⟨u,v,w,z⟩,fit⟩
  dsimp only [expand] at *
  rw [mod]
  dsimp [residue,whole,Fin.ofNat]
  congr 1 <;> omega

private theorem sigma_eq {n : ℕ} {x y : (r : Residues) × Bucket n r}
    (h : x.1=y.1) (k : x.2.1.1=y.2.1.1) : x=y := by
  rcases x with ⟨r,⟨⟨f,hf⟩,hc⟩⟩
  rcases y with ⟨s,⟨⟨g,hg⟩,hd⟩⟩
  change r=s at h
  change f=g at k
  subst s;subst g;rfl

def groupByResidue (n : ℕ) : Partitions n ≃ (r : Residues) × Bucket n r where
  toFun := pack
  invFun v := ⟨expand n v.1 v.2.1.1,expand_mass n v.1 v.2⟩
  left_inv p := Subtype.ext (expand_back p)
  right_inv v := by
    rcases v with ⟨r,q⟩
    exact sigma_eq (split_residue n r q.1.1) (split_whole n r q.1.1)

theorem simplex_card (n : ℕ) : Nat.card (Simplex n)=(n+3).choose 3 := by
  rw [Simplex,←Nat.card_congr (Sym.equivNatSumOfFintype (Fin 4) n),Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,
    Fintype.card_fin,show 4+n-1=n+3 by omega,Nat.choose_symm_add]

theorem bucket_card (n : ℕ) (r : Residues) :
    Nat.card (Bucket n r)=if residueMass r≤n then ((n-residueMass r)/6+3).choose 3 else 0 := by
  split_ifs with h
  · exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => h)).trans (simplex_card _)
  · let : IsEmpty (Bucket n r) := ⟨fun v => h v.2⟩
    exact Nat.card_of_isEmpty

theorem partition_formula (n : ℕ) : partitionCount n=
    ∑ r : Residues,if residueMass r≤n then ((n-residueMass r)/6+3).choose 3 else 0 := by
  let (r : Residues) : Finite (Simplex ((n-residueMass r)/6)) :=
    Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin 4) _)
  let (r : Residues) : Finite (Bucket n r) := Finite.of_injective Subtype.val Subtype.val_injective
  rw [partitionCount,Nat.card_congr (groupByResidue n),Nat.card_sigma]
  exact sum_congr rfl fun _ _ => bucket_card ..

#print axioms groupByResidue
#print axioms partition_formula
end
end Erdos722.ConjugacyMultiplicity
