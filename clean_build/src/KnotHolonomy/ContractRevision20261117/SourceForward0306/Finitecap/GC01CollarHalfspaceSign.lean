import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FlowNormalSign
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarCoordinateDerivative
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- An actual open neighborhood on which the ambient flow coordinates
preserve and reflect the positive halfspace and its zero boundary. -/
theorem collarCoordinateFlow4_halfspace_sign
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hv : LipschitzWith K v) (hv1 : ContDiff ℝ 1 v)
    (q : EuclideanSpace ℝ (Fin 4)) (hq : q.ofLp 0 = 0)
    (hw : 0 < (v q).ofLp 0) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U ∧ q ∈ U ∧
      ∀ z ∈ U, (0 ≤ (collarCoordinateFlow4 v hv z).ofLp 0 ↔ 0 ≤ z.ofLp 0) ∧
        ((collarCoordinateFlow4 v hv z).ofLp 0 = 0 ↔ z.ofLp 0 = 0) := by
  obtain ⟨δ,hδ,hsign⟩ := finiteGlobalFlow_normal_sign v hv hv1 q hw
  let U : Set (EuclideanSpace ℝ (Fin 4)) :=
    {z | dist (z - normalProjection4 z) q < δ} ∩ {z | |z.ofLp 0| < δ}
  have hU : IsOpen U :=
    (isOpen_lt ((continuous_id.sub normalProjection4.continuous).dist continuous_const)
      continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 4)).continuous.abs continuous_const)
  have hP : normalProjection4 q = 0 := by
    change q.ofLp 0 • normalUnit4 = 0
    rw [hq,zero_smul]
  have hqU : q ∈ U := by
    change dist (q - normalProjection4 q) q < δ ∧ |q.ofLp 0| < δ
    simpa only [hP,hq,sub_zero,dist_self,abs_zero] using And.intro hδ hδ
  refine ⟨U,hU,hqU,?_⟩
  intro z hz
  have hy0 : (z - normalProjection4 z).ofLp 0 = 0 := by
    change z.ofLp 0 - (normalProjection4 z).ofLp 0 = 0
    rw [normalProjection4_zero_coordinate,sub_self]
  exact hsign (z - normalProjection4 z) hz.1 hy0 (z.ofLp 0) hz.2

#print axioms collarCoordinateFlow4_halfspace_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
