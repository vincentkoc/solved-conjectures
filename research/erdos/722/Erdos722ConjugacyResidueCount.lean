import Erdos722SteinerConjugacyClasses
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-! # The 648 residue terms in the unmarked point-group class count -/
namespace Erdos722.ConjugacyCensus
open Equiv Finset
noncomputable section

abbrev Residues := Fin 6 × Fin 2 × Fin 3 × Fin 6 × Fin 3
def residueWeight (r : Residues) := r.1.val+3*r.2.1.val+2*r.2.2.1.val+r.2.2.2.1.val+2*r.2.2.2.2.val

def residue (p : Parts) : Residues := (Fin.ofNat 6 p.unused,Fin.ofNat 2 p.minimum,Fin.ofNat 3 p.middleGap,
  Fin.ofNat 6 p.upperGap,Fin.ofNat 3 p.relation)
def whole (p : Parts) : Fin 6 → ℕ := ![p.core/6,p.unused/6,p.minimum/2,p.middleGap/3,p.upperGap/6,p.relation/3]

def Simplex (n : ℕ) := {f : Fin 6 → ℕ // ∑ i,f i=n}

private theorem six_sum (f : Fin 6 → ℕ) : ∑ i,f i=f 0+f 1+f 2+f 3+f 4+f 5 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem decomposes (p : Parts) : weight p=6*(∑ i,whole p i)+p.core%6+residueWeight (residue p) := by
  rcases p with ⟨k,t,u,v,w,h⟩
  rw [six_sum]
  dsimp [weight,whole,residueWeight,residue,Fin.ofNat]
  omega

def Bucket (d : ℕ) (r : Residues) := {_f : Simplex ((d-residueWeight r)/6) // residueWeight r≤d}

def pack {d : ℕ} (p : Slice d) : (r : Residues) × Bucket d r := by
  have eq := decomposes p.1
  rw [p.2] at eq
  exact ⟨residue p.1,⟨whole p.1,by omega⟩,by omega⟩

def expand (d : ℕ) (r : Residues) (f : Fin 6 → ℕ) : Parts :=
  ⟨6*f 0+(d-residueWeight r)%6,6*f 1+r.1.val,2*f 2+r.2.1.val,3*f 3+r.2.2.1.val,
    6*f 4+r.2.2.2.1.val,3*f 5+r.2.2.2.2.val⟩

theorem expand_weight (d : ℕ) (r : Residues) (q : Bucket d r) : weight (expand d r q.1.1)=d := by
  have h := q.1.2
  have cut := q.2
  rw [six_sum] at h
  dsimp only [weight,expand]
  dsimp only [residueWeight] at cut h ⊢
  omega

private theorem unpack_residue (d : ℕ) (r : Residues) (f : Fin 6 → ℕ) : residue (expand d r f)=r := by
  rcases r with ⟨a,b,c,e,g⟩
  have one (n q : ℕ) (i : Fin (n+1)) : Fin.ofNat (n+1) ((n+1)*q+i.val)=i := by
    apply Fin.ext
    change ((n+1)*q+i.val)%(n+1)=i.val
    simp [Nat.add_mod,Nat.le_of_lt_succ i.isLt]
  exact Prod.ext (one 5 _ a) (Prod.ext (one 1 _ b) (Prod.ext (one 2 _ c) (Prod.ext (one 5 _ e) (one 2 _ g))))

private theorem unpack_whole (d : ℕ) (r : Residues) (f : Fin 6 → ℕ) : whole (expand d r f)=f := by
  funext i
  have a := r.1.isLt
  have b := r.2.1.isLt
  have c := r.2.2.1.isLt
  have e := r.2.2.2.1.isLt
  have g := r.2.2.2.2.isLt
  fin_cases i <;> dsimp [whole,expand] <;> omega

private theorem expand_back {d : ℕ} (p : Slice d) : expand d (residue p.1) (whole p.1)=p.1 := by
  have eq := decomposes p.1
  rw [p.2] at eq
  have mod : (d-residueWeight (residue p.1))%6=p.1.core%6 := by omega
  rcases p with ⟨⟨k,t,u,v,w,h⟩,fit⟩
  dsimp only [expand] at *
  rw [mod]
  dsimp [residue,whole,Fin.ofNat]
  congr 1 <;> omega

private theorem sigma_eq {d : ℕ} {x y : (r : Residues) × Bucket d r}
    (h : x.1=y.1) (k : x.2.1.1=y.2.1.1) : x=y := by
  rcases x with ⟨r,⟨⟨f,hf⟩,hc⟩⟩
  rcases y with ⟨s,⟨⟨g,hg⟩,hd⟩⟩
  change r=s at h
  change f=g at k
  subst s;subst g;rfl

def buckets (d : ℕ) : Slice d ≃ (r : Residues) × Bucket d r where
  toFun := pack
  invFun v := ⟨expand d v.1 v.2.1.1,expand_weight d v.1 v.2⟩
  left_inv p := Subtype.ext (expand_back p)
  right_inv v := by
    rcases v with ⟨r,q⟩
    exact sigma_eq (unpack_residue d r q.1.1) (unpack_whole d r q.1.1)

theorem simplex_card (n : ℕ) : Nat.card (Simplex n)=(n+5).choose 5 := by
  rw [Simplex,←Nat.card_congr (Sym.equivNatSumOfFintype (Fin 6) n),Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,
    Fintype.card_fin,show 6+n-1=n+5 by omega,Nat.choose_symm_add]

theorem bucket_card (d : ℕ) (r : Residues) :
    Nat.card (Bucket d r)=if residueWeight r≤d then ((d-residueWeight r)/6+5).choose 5 else 0 := by
  split_ifs with h
  · exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => h)).trans (simplex_card _)
  · let : IsEmpty (Bucket d r) := ⟨fun v => h v.2⟩
    exact Nat.card_of_isEmpty

theorem class_count (d : ℕ) : Nat.card (Slice d)=
    ∑ r : Residues,if residueWeight r≤d then ((d-residueWeight r)/6+5).choose 5 else 0 := by
  let (r : Residues) : Finite (Simplex ((d-residueWeight r)/6)) :=
    Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin 6) _)
  let (r : Residues) : Finite (Bucket d r) := Finite.of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_congr (buckets d),Nat.card_sigma]
  exact sum_congr rfl fun _ _ => bucket_card ..

#print axioms buckets
#print axioms simplex_card
#print axioms class_count
end
end Erdos722.ConjugacyCensus
