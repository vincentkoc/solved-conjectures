import TaxicabQuinticMultisetCount

/-! Splitting arbitrary positive representations into disjoint primitive gcd layers. -/
namespace Taxicab.FifthPowerFactors
open Finset

def layers (x : ℕ) := x.divisors.filter fun d => d^5 ∣ x
def scale (d : ℕ) (z : ℕ × ℕ) : ℕ × ℕ := (d*z.1,d*z.2)
def layer (x d : ℕ) := (primitiveReps (x/d^5)).image (scale d)

private theorem scale_gcd {x d : ℕ} {v : ℕ × ℕ} (h : v∈layer x d) : v.1.gcd v.2=d := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  change (d*z.1).gcd (d*z.2)=d
  rw [Nat.gcd_mul_left,(mem_primitive.mp hz).cop.gcd_eq_one,mul_one]

private theorem mem_union_layers (x : ℕ) : reps x = (layers x).biUnion (layer x) := by
  ext z
  constructor
  · intro h
    obtain ⟨p,ord,v⟩ := mem_reps.mp h
    let d := z.1.gcd z.2
    have dp : 0<d := Nat.gcd_pos_of_pos_left _ p
    obtain ⟨a,b,cop,ha,hb⟩ := Nat.exists_coprime z.1 z.2
    change z.1=a*d at ha
    change z.2=b*d at hb
    have xeq : x=(a^5+b^5)*d^5 := by rw [← v,ha,hb]; ring
    have val : a^5+b^5=x/d^5 := by rw [xeq,Nat.mul_div_cancel _ (by positivity)]
    have xp : x≠0 := by rw [← v]; positivity
    have hd : d∈layers x := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(dvd_pow_self d (by decide : 5≠0)).trans (Dvd.intro_left _ xeq.symm),xp⟩,Dvd.intro_left _ xeq.symm⟩
    have pp : 0<a := by by_contra! no; rw [show a=0 by omega,zero_mul] at ha; omega
    have ab : a≤b := by rw [ha,hb] at ord; exact Nat.le_of_mul_le_mul_right ord dp
    refine mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨(a,b),mem_primitive.mpr ⟨pp,ab,val,cop⟩,?_⟩⟩
    exact Prod.ext ((Nat.mul_comm d a).trans ha.symm) ((Nat.mul_comm d b).trans hb.symm)
  · intro h
    obtain ⟨d,hd,hh⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    obtain ⟨hdv,dvd⟩ := mem_filter.mp hd
    have dp : 0<d := Nat.pos_of_mem_divisors hdv
    obtain ⟨pos,ord,val,_⟩ := mem_primitive.mp hz
    apply mem_reps.mpr
    refine ⟨Nat.mul_pos dp pos,Nat.mul_le_mul_left d ord,?_⟩
    change (d*z.1)^5+(d*z.2)^5=x
    rw [mul_pow,mul_pow,← Nat.mul_add,val,Nat.mul_div_cancel' dvd]

theorem exact_layers (x : ℕ) : (reps x).card =
    ∑ d ∈ layers x,(primitiveReps (x/d^5)).card := by
  rw [mem_union_layers,card_biUnion]
  · apply sum_congr rfl
    intro d hd
    have dp := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
    apply card_image_of_injOn
    intro z hz w hw eq
    have l := congrArg Prod.fst eq
    have r := congrArg Prod.snd eq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left dp l) (Nat.eq_of_mul_eq_mul_left dp r)
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro z a b
    exact ne ((scale_gcd a).symm.trans (scale_gcd b))

theorem unrestricted_bound {x n : ℕ} (h : IsTaxicabFor' 5 2 n x) :
    n ≤ ∑ d ∈ layers x,(eligible (x/d^5)).card.choose ((eligible (x/d^5)).card/2) := by
  have card := (original_multiplicity _ _).mp h
  rw [exact_layers] at card
  exact card.trans (sum_le_sum fun d _ => primitive_count (x/d^5))

#print axioms Taxicab.FifthPowerFactors.exact_layers
#print axioms Taxicab.FifthPowerFactors.unrestricted_bound
end Taxicab.FifthPowerFactors
