import Green33EvenOrderDoublingCosets
import Green33SecondFourthCorrelation

/-! Mixed inner differences of the second and fourth dilations are
second-dilation counts summed over one doubling fiber. -/
namespace Green33EvenOrderDefect
open Finset Green33CrossDilation Green33DilatedProfile Green33ReflectionRigidity
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem composite_fibers (φ ψ:G→+G) (B C:ℕ)
    (left:∀ v,(groupFiber φ v).card≤B) (right:∀ v,(groupFiber ψ v).card≤C) (t:G):
    (groupFiber (φ.comp ψ) t).card≤B*C:=by
  let U:=groupFiber φ t
  have eq:(∑ v∈U,(groupFiber ψ v).card)=(groupFiber (φ.comp ψ) t).card:=by
    simpa [U,groupFiber] using sum_card_fiberwise_eq_card_filter (univ:Finset G) U ψ
  rw [←eq]
  calc _≤∑ _v∈U,C:=sum_le_sum (fun v _=>right v)
       _=U.card*C:=by simp
       _≤B*C:=Nat.mul_le_mul_right C (left t)

theorem four_fibers (T:ℕ) (cap:(Green33TorsionDeficit.twoTorsion G).card≤T) (t:G):
    (groupFiber ((doubling G).comp (doubling G)) t).card≤T*T:=by
  have b (v:G):(groupFiber (doubling G) v).card≤T:=by rw [doubling_fiber_count];split_ifs <;> omega
  exact composite_fibers _ _ T T b b t

theorem inner_fiber_mass (D:Finset G) (st:reflectedPart D 0=D) (t:G):
    slopeDiff D fourfold twice t=∑ v∈groupFiber (doubling G) t,dilated D v:=by
  let P:=D×ˢD
  let f (p:G×G):=p.1-twice p.2
  let U:=groupFiber (doubling G) t
  have fibers:=sum_card_fiberwise_eq_card_filter P U f
  have cell (v:G):(P.filter (fun p=>f p=v)).card=dilated D v:=by
    rw [←double_count]
    let perm: (G×G)≃(G×G):=(Equiv.refl G).prodCongr (Equiv.neg G)
    apply card_equiv perm
    rintro ⟨a,b⟩
    have neg:-b∈D ↔ b∈D:=by simpa only [st,zero_sub] using reflect_mem_iff D 0 b
    change (a,b)∈P.filter (fun p=>f p=v) ↔ (a,-b)∈(D×ˢD).filter (fun p:G×G=>p.1+twice p.2=v)
    simp only [P,f,mem_filter,mem_product,neg,twice,←neg_add,sub_eq_add_neg]
  change _=∑ v∈U,dilated D v
  simp_rw [←cell]
  rw [fibers];unfold slopeDiff;congr 1;ext p
  simp only [P,U,groupFiber,mem_filter,mem_product,mem_univ,true_and,f]
  have eq:doubling G (p.1-twice p.2)=twice p.1-fourfold p.2:=by rw [map_sub];rfl
  rw [eq]

theorem inner_fiber_cap (D:Finset G) (st:reflectedPart D 0=D) (M T:ℕ)
    (cap:∀ v,dilated D v≤M) (tors:(Green33TorsionDeficit.twoTorsion G).card≤T) (t:G):
    slopeDiff D fourfold twice t≤T*M:=by
  rw [inner_fiber_mass D st t]
  apply (sum_le_sum (s:=groupFiber (doubling G) t) (fun v _=>cap v)).trans
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,doubling_fiber_count]
  split_ifs <;> simp_all [Nat.mul_le_mul_right]

#print axioms four_fibers
#print axioms inner_fiber_mass
#print axioms inner_fiber_cap
end Green33EvenOrderDefect
