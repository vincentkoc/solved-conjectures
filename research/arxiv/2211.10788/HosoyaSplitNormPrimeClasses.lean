import HosoyaSquareSumContent
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Finite content tests and prime witnesses for a sum of two squares in a residue class. -/

namespace Arxiv.«2211.10788».SquareSumIndices

def Certificate (g u v : ℕ) : Prop :=
  ∃ h : ℕ, h∣g ∧ h.Coprime v ∧ NormSum (g*h) ∧ u ≡ h [MOD v.gcd 4]

/-- The only compatibility left for a split prime is between the class modulo
v and the prescribed class 1 modulo 4. -/
theorem split_prime_return {u h v : ℕ} (vp : 0<v) (cu : u.Coprime v) (ch : h.Coprime v)
    (compat : u ≡ h [MOD v.gcd 4]) (B : ℕ) :
    ∃ p>B,p.Prime ∧ p ≡ 1 [MOD 4] ∧ h*p ≡ u [MOD v] := by
  let k := v.totient-1
  let c := u*h^k
  have add : k+1=v.totient := Nat.sub_add_cancel (Nat.totient_pos.mpr vp)
  have eq : h*h^k=h^v.totient := by rw [←add,pow_succ']
  have inv : h*h^k ≡ 1 [MOD v] := eq ▸ Nat.ModEq.pow_totient ch
  have product : h*c ≡ u [MOD v] := by
    calc
      h*c = u*(h*h^k) := by dsimp [c];ring
      _ ≡ u*1 [MOD v] := inv.mul_left u
      _ = u := Nat.mul_one _
  have cc : c.Coprime v := cu.mul_left (ch.pow_left k)
  have small : c ≡ 1 [MOD v.gcd 4] :=
    (compat.mul_right (h^k)).trans (inv.of_dvd (Nat.gcd_dvd_left v 4))
  let z := Nat.chineseRemainder' small
  have zv : (z:ℕ).Coprime v := z.property.1.gcd_eq.trans cc.gcd_eq_one
  have z4 : (z:ℕ).Coprime 4 := z.property.2.gcd_eq.trans (by decide)
  obtain ⟨p,size,hp,mod⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (Nat.mul_ne_zero vp.ne' (by decide : 4≠0)) (zv.mul_right z4)
  have four := (mod.of_dvd (dvd_mul_left 4 v)).trans z.property.2
  have pv := (mod.of_dvd (dvd_mul_right v 4)).trans z.property.1
  exact ⟨p,size,hp,four,(pv.mul_left h).trans product⟩

theorem certificate_of_norm {g u v w : ℕ} (gp : 0<g) (wp : 0<w) (cu : u.Coprime v)
    (res : w ≡ u [MOD v]) (norm : NormSum (g*w)) : Certificate g u v := by
  let h := g.gcd w
  have cw : w.Coprime v := res.gcd_eq.trans cu.gcd_eq_one
  have div : h∣w := Nat.gcd_dvd_right g w
  have eq : h*(w/h)=w := Nat.mul_div_cancel' div
  obtain ⟨carrier,quot⟩ := split_content gp wp norm
  have hm := norm_compatible quot (cw.of_dvd_left (Nat.div_dvd_of_dvd div))
  refine ⟨h,Nat.gcd_dvd_left g w,cw.of_dvd_left div,carrier,?_⟩
  calc
    u ≡ w [MOD v.gcd 4] := res.symm.of_dvd (Nat.gcd_dvd_left v 4)
    _ = h*(w/h) := eq.symm
    _ ≡ h*1 [MOD v.gcd 4] := hm.mul_left h
    _ = h := Nat.mul_one _

/-- One bounded carrier works for infinitely many split primes. -/
theorem certificate_prime_witness {g u v : ℕ} (vp : 0<v) (cu : u.Coprime v) (cert : Certificate g u v) :
    ∃ h : ℕ, h∣g ∧ NormSum (g*h) ∧ ∀ B : ℕ, ∃ p>B,
      p.Prime ∧ p ≡ 1 [MOD 4] ∧ h*p ≡ u [MOD v] ∧ NormSum (g*h*p) := by
  obtain ⟨h,dv,ch,base,compatible⟩ := cert
  refine ⟨h,dv,base,fun B => ?_⟩
  obtain ⟨p,big,hp,split,rec⟩ := split_prime_return vp cu ch compatible B
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,pe⟩ := Nat.Prime.sq_add_sq (p:=p) (by
    have rem : p%4=1 := split
    omega)
  obtain ⟨x,y,eq⟩ := base
  exact ⟨p,big,hp,split,rec,Nat.sq_add_sq_mul eq pe.symm⟩

#print axioms split_prime_return
#print axioms certificate_of_norm
#print axioms certificate_prime_witness

end Arxiv.«2211.10788».SquareSumIndices
