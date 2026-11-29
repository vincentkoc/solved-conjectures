import Mathlib

/-! A separated integer Sidon construction with one pair of each small positive difference. -/
namespace Green33DenseProgressions.Sharp
def radix (B : ℕ) := 4*B+1
def center (B i : ℕ) := radix B*(i+radix B*i^2)

theorem center_mono (B : ℕ) {i j : ℕ} (h : i≤j) : center B i≤center B j := by
  unfold center
  gcongr

private theorem digits {r a b x y : ℕ} (ha : a<r) (hb : b<r)
    (eq : r*x+a=r*y+b) : a=b ∧ x=y := by
  have low := congrArg (·%r) eq
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at low
  exact ⟨low,Nat.eq_of_mul_eq_mul_left (by omega : 0<r) (by omega)⟩

private theorem quadratic_pair {i j u v : ℕ} (s : i+j=u+v) (q : i^2+j^2=u^2+v^2) :
    (i=u ∧ j=v) ∨ (i=v ∧ j=u) := by
  zify at s q ⊢
  have jval : (j:ℤ)=(u:ℤ)+v-i := by omega
  rw [jval] at q
  have eq : ((i:ℤ)-u)*(i-v)=0 := by nlinarith only [q]
  rcases mul_eq_zero.mp eq with h|h <;> omega

/-- Equality of two low-offset block sums determines the offset and the
unordered pair of block indices. -/
theorem decode {B i j u v a b : ℕ} (hi : i≤B) (hj : j≤B) (hu : u≤B) (hv : v≤B)
    (ha : a<radix B) (hb : b<radix B)
    (eq : center B i+center B j+a=center B u+center B v+b) :
    a=b ∧ ((i=u ∧ j=v) ∨ (i=v ∧ j=u)) := by
  let R := radix B
  have code (i j a : ℕ) : R*(R*(i^2+j^2)+(i+j))+a=center B i+center B j+a := by
    unfold center
    change R*(R*(i^2+j^2)+(i+j))+a=R*(i+R*i^2)+R*(j+R*j^2)+a
    ring
  obtain ⟨ab,h⟩ := digits ha hb ((code i j a).trans (eq.trans (code u v b).symm))
  have ij : i+j<R := by dsimp [R,radix];omega
  have uv : u+v<R := by dsimp [R,radix];omega
  obtain ⟨s,q⟩ := digits ij uv h
  exact ⟨ab,quadratic_pair s q⟩

/-- The two labels of block `i` have offsets zero and `i`. Their unordered
sums determine both labels, including when both belong to one block. -/
theorem unique_labels {B i j u v a b c e : ℕ}
    (hi : i≤B) (hj : j≤B) (hu : u≤B) (hv : v≤B)
    (ha : a=0 ∨ a=i) (hb : b=0 ∨ b=j) (hc : c=0 ∨ c=u) (he : e=0 ∨ e=v)
    (eq : (center B i+a)+(center B j+b)=(center B u+c)+(center B v+e)) :
    (center B i+a=center B u+c ∧ center B j+b=center B v+e) ∨
    (center B i+a=center B v+e ∧ center B j+b=center B u+c) := by
  have lo : a+b<radix B := by unfold radix;omega
  have lo' : c+e<radix B := by unfold radix;omega
  obtain ⟨off,idx⟩ := decode hi hj hu hv lo lo' (by omega)
  rcases idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> by_cases same : i=j
  all_goals first | subst j;omega | omega

#print axioms radix
#print axioms center
#print axioms center_mono
#print axioms decode
#print axioms unique_labels
end Green33DenseProgressions.Sharp
