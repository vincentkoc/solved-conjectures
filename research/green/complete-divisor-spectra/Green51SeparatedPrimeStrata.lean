import Green51CompleteDivisorRows

/-! # Sharp simultaneous root counts on squarefree row sizes with prescribed prime-factor count -/

open scoped Pointwise

namespace Green51FullDivisorSpectra

open Finset Green50Downsets Green51NestedRootSizes
open scoped Classical Pointwise

def Stratum (r k : ℕ) : Prop := Full r k ∧ Squarefree k ∧ k.primeFactors.card=r ∧
  k.divisors.card=2^r ∧ (readouts k).card=2^(r-1)

theorem stratum_prime {p : ℕ} (hp : p.Prime) (large : 10≤p) : Stratum 1 p := by
  refine ⟨prime_row hp large,hp.squarefree,by simp [hp],by simp [hp.divisors,hp.ne_one.symm],?_⟩
  simp [readouts,hp.divisors,Nat.div_self hp.pos,add_comm]

theorem stratum_step {r k p : ℕ} (s : Stratum r k) (hp : p.Prime)
    (gap : 32*(2^(r+1)*k)≤p) : Stratum (r+1) (k*p) := by
  obtain ⟨full,sq,cnt,divs,_⟩ := s
  obtain ⟨n,T,v,hn,z,nz,hole,sz,room,all,vals,count⟩ := extend_exact full hp gap
  have kp : 0<k := by
    obtain ⟨_,B,_,_,zz,_,_,eq,_,_⟩ := full
    exact eq ▸ card_pos.mpr ⟨0,zz⟩
  have scale : 0<2^(r+1) := by positivity
  have le : k≤2^(r+1)*k := Nat.le_mul_of_pos_left _ scale
  have gt : k<p := by omega
  have cp : k.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt kp gt)).symm
  have dis := (Nat.disjoint_primeFactors kp.ne' hp.ne_zero).mpr cp
  refine ⟨⟨n,T,v,hn,z,nz,hole,sz,room,all⟩,(Nat.squarefree_mul cp).mpr ⟨sq,hp.squarefree⟩,?_,?_,?_⟩
  · rw [cp.primeFactors_mul,card_union_of_disjoint dis,cnt]; simp [hp]
  · rw [cp.card_divisors_mul,divs,hp.divisors]; simp [hp.ne_one.symm,pow_succ]
  · rw [←vals,count,divs,Nat.add_sub_cancel]

theorem stratum_supply (j M : ℕ) :
    ∃ k : ℕ, M<k ∧ (∀ p∈k.primeFactors, M<p) ∧ Stratum (j+1) k := by
  induction j with
  | zero =>
    obtain ⟨p,gt,hp⟩ := Nat.exists_infinite_primes (max (M+1) 10)
    exact ⟨p,by omega,fun z hz => by
      have eq : z=p := by simpa [hp] using hz
      omega,stratum_prime hp (by omega)⟩
  | succ j ih =>
    obtain ⟨k,old,rest,s⟩ := ih
    obtain ⟨p,gt,hp⟩ := Nat.exists_infinite_primes (max (M+1) (32*(2^(j+1+1)*k)))
    have kp : 0<k := by omega
    refine ⟨k*p,(Nat.lt_of_lt_of_le old (Nat.le_mul_of_pos_right _ hp.pos)),?_,stratum_step s hp (by omega)⟩
    intro x hx
    rw [Nat.primeFactors_mul kp.ne' hp.ne_zero] at hx
    rcases mem_union.mp hx with h|h
    · exact rest x h
    · have eq : x=p := by simpa [hp] using h
      omega

theorem sharp_spectrum (j M : ℕ) :
    ∃ (k n : ℕ) (B : Finset (Cube n)) (u : Cube n), M<k ∧ Squarefree k ∧ k.primeFactors.card=j+1 ∧
      (∀ p∈k.primeFactors, M<p) ∧ u≠0 ∧ B+B=univ.erase u ∧ B.card=k ∧
      2^n≤2^(j+2)*k ∧ rootSizes B=readouts k ∧ (rootSizes B).card=2^j := by
  obtain ⟨k,gt,pr,⟨⟨n,B,u,_,z,nz,hole,sz,room,all⟩,sq,cnt,_,rds⟩⟩ := stratum_supply j M
  have vals : rootSizes B=readouts k := sz ▸ realize_readouts nz hole (card_pos.mpr ⟨0,z⟩) all
  exact ⟨k,n,B,u,gt,sq,cnt,pr,nz,hole,sz,room,vals,by simpa [vals] using rds⟩

end Green51FullDivisorSpectra

#print axioms Green51FullDivisorSpectra.Stratum
#print axioms Green51FullDivisorSpectra.stratum_prime
#print axioms Green51FullDivisorSpectra.stratum_step
#print axioms Green51FullDivisorSpectra.stratum_supply
#print axioms Green51FullDivisorSpectra.sharp_spectrum
