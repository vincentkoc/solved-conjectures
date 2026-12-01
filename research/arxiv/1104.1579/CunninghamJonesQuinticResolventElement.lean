import CunninghamJonesQuinticPentagonCertificate
import CunninghamJonesQuinticDividedDifferences

/-! Four actual roots in a coefficient field produce a root of the integral sextic. -/
namespace CunninghamChain.QuinticRunge

theorem resolvent_element {K : Type*} [Field K] {m a b c d : K}
    (ha : fiveVal m a=0) (hb : fiveVal m b=0) (hc : fiveVal m c=0) (hd : fiveVal m d=0)
    (ba : b≠a) (ca : c≠a) (da : d≠a) (cb : c≠b) (db : d≠b) (dc : d≠c) :
    ∃ y : K,horner (horner (fun n : ℤ => (n:K)) m) y resolventData=0 := by
  obtain ⟨hm,hb₄,hc₃,hd₂⟩ := divided_relations ha hb hc hd ba ca da cb db dc
  let va := horner (fun n : ℤ => (n:K)) a
  have ea : Evaluation oa va := poly_evaluation (integer_evaluation K) a none trivial
  have ha' : va ar=a := variable_value (integer_evaluation K) a
  have rb : Satisfies va b (some (rel4 oa ar)) := by
    change b^4=horner va b _
    rw [horner_map va,rel4_value ea,ha']
    exact hb₄
  let vb := horner va b
  have eb : Evaluation ob vb := poly_evaluation ea b _ rb
  have hb' : vb br=b := variable_value ea b
  have ha₁ : vb [ar]=a := (constant_value ..).trans ha'
  have rc : Satisfies vb c (some (rel3 ob [ar] br)) := by
    change c^3=horner vb c _
    rw [horner_map vb,rel3_value eb,ha₁,hb']
    exact hc₃
  let vc := horner vb c
  have ec : Evaluation oc vc := poly_evaluation eb c _ rc
  have hc' : vc cr=c := variable_value eb c
  have ha₂ : vc [[ar]]=a := (constant_value ..).trans ha₁
  have hb₂ : vc [br]=b := (constant_value ..).trans hb'
  have rd : Satisfies vc d (some (rel2 oc [[ar]] [br] cr)) := by
    change d^2=horner vc d _
    rw [horner_map vc,rel2_value ec,ha₂,hb₂,hc']
    exact hd₂
  let vd := horner vc d
  have ed : Evaluation od vd := poly_evaluation ec d _ rd
  have vs : va (shiftAt oa ar)=m := by
    rw [shiftAt,eval_int ea,ha',hm]
    simp [shiftAt,atInt,atList,horner,ringOps]
  have vm : vd [[[shiftAt oa ar]]]=m :=
    (constant_value ..).trans ((constant_value ..).trans ((constant_value ..).trans vs))
  refine ⟨vd thetaR,?_⟩
  have eq := ed.zero _ pentagon_remainder
  rwa [eval_two ed,vm] at eq

#print axioms resolvent_element
end CunninghamChain.QuinticRunge
