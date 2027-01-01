import Axis708FiniteAffineTranslation
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
theorem shortNormalConnectorAvoidsZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x w : E) (hw : ‖w‖<‖x‖) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    x+t • w≠0 := by
  intro zero
  have eq : x=-(t • w) := eq_neg_of_add_eq_zero_left zero
  have bound : ‖x‖≤‖w‖ := by
    rw [eq,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg w) ht.2
  exact (not_lt_of_ge bound) hw

theorem shortNormalConnectorDisplacement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x w : E) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    dist (x+t • w) x ≤ ‖w‖ := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg w) ht.2

abbrev AxisNormalBox := AxisNormalPlane × AxisNormalPlane
def normalAxis : Set AxisNormalBox := {z | z.2=0}

theorem finiteAffineBoxAxisAvoidance {ι : Type*}
    (s : Finset ι) (a b : ι → AxisNormalBox) (eps : ℝ) (he : 0<eps) :
    ∃ w : AxisNormalPlane, ‖w‖<eps ∧ ∀ i∈s,∀ t : ℝ,
      a i + t • (b i-a i) + (0,w) ∉ normalAxis := by
  obtain ⟨w,hw,h⟩ := finiteAffineNormalTranslation s (fun i=>(a i).2) (fun i=>(b i).2) eps he
  exact ⟨w,hw,h⟩

theorem endpointFixedNormalConnectors (a b : AxisNormalBox) (w : AxisNormalPlane)
    (ha : ‖w‖<‖a.2‖) (hb : ‖w‖<‖b.2‖) :
    (∀ t∈Icc (0:ℝ) 1,a+t • (0,w)∉normalAxis) ∧
    (∀ t∈Icc (0:ℝ) 1,b+(1-t) • (0,w)∉normalAxis) ∧
    (a+(0:ℝ) • (0,w)=a) ∧ (a+(1:ℝ) • (0,w)=a+(0,w)) ∧
    (b+(1-(0:ℝ)) • (0,w)=b+(0,w)) ∧ (b+(1-(1:ℝ)) • (0,w)=b) := by
  refine ⟨?_,?_,by simp,by simp,by simp,by simp⟩
  · intro t ht
    exact shortNormalConnectorAvoidsZero a.2 w ha t ht
  · intro t ht
    exact shortNormalConnectorAvoidsZero b.2 w hb (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
#print axioms shortNormalConnectorAvoidsZero
#print axioms shortNormalConnectorDisplacement
#print axioms finiteAffineBoxAxisAvoidance
#print axioms endpointFixedNormalConnectors
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
