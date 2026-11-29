import Erdos478CanonicalAnchorQuotients

/-! # Actual factorial windows beginning at the floors of rational multiples of p -/
namespace Erdos478.AnchorQuotients.Anchor

/-- Moving starts in the canonical positive interval for every reduced proper fraction.
The parameter computation uses only integer division and remainder. -/
def ofFraction {p : ℕ} [hp : Fact p.Prime] (m q : ℕ) (hm : 0<m) (mq : m<q) (qp : q<p)
    (red : m.Coprime q) (ℓ : ℕ) : Anchor ℓ (q.factorization ℓ) p := by
  let r := (m*p)%q
  let s := (m*p)/q
  have qpos : 0<q := hm.trans mq
  have rem : r<q := Nat.mod_lt _ qpos
  have cop : (m*p).Coprime q :=
    red.mul_left ((hp.out.coprime_iff_not_dvd.mpr (fun hd => qp.not_ge (Nat.le_of_dvd qpos hd))))
  have remcop : r.Coprime q := by
    change Nat.gcd ((m*p)%q) q=1
    simpa only [Nat.gcd_rec q (m*p),Nat.gcd_comm (m*p) q] using cop.gcd_eq_one
  have rp : 0<r := by
    by_contra! z
    have zero : r=0 := by omega
    rw [zero,Nat.coprime_zero_left] at remcop
    omega
  have div : r+q*s=m*p := Nat.mod_add_div ..
  have spos : 0<s := (Nat.div_pos (qp.le.trans (Nat.le_mul_of_pos_left p hm)) qpos)
  have slt : s<p := (Nat.div_lt_iff_lt_mul qpos).mpr (by nlinarith [Nat.mul_lt_mul_of_pos_right mq hp.out.pos])
  refine ⟨q,q-r,s,by omega,by omega,qp,spos,slt,(Nat.coprime_self_sub_left rem.le).mpr remcop,rfl,?_⟩
  have em : ((r+q*s:ℕ):ZMod p)=((m*p:ℕ):ZMod p) := congrArg (fun n : ℕ => (n:ZMod p)) div
  push_cast at em
  simp only [ZMod.natCast_self,mul_zero] at em
  rw [Nat.cast_sub rem.le]
  linear_combination em

@[simp] theorem ofFraction_start {p : ℕ} [Fact p.Prime] {m q : ℕ} (hm : 0<m) (mq : m<q) (qp : q<p)
    (red : m.Coprime q) (ℓ : ℕ) : (ofFraction m q hm mq qp red ℓ).s=m*p/q := rfl

#print axioms ofFraction
end Erdos478.AnchorQuotients.Anchor
