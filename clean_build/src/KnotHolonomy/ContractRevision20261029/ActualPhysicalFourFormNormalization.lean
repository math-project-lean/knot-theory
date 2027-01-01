import KnotHolonomy.ContractRevision20261029.ActualReferenceChernWeilCoefficients

/-!
The physical coefficients used by the original kappa density are identified
with the SAME actual native Chern--Weil four-form whose genuine transgression
was proved in the canonical providers. The physical ambient connection is
S.ambientReference throughout; it is never replaced by characteristic B0.
All coordinate choices disappear by the existing actual matrix/trace theorem.
The original complement inclusion, orientation and normalization are retained.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTrace
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFourForm
open KnotHolonomy.ContractRevision20261029.ActualComplementCurvatureRestriction
open KnotHolonomy.ContractRevision20261029.ActualReferenceChernWeilCoefficients

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalFourFormNormalization
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Literal normalized pullback of the already constructed actual physical
Chern--Weil four-form by the genuine original complement inclusion. -/
def physicalC2FourForm (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts;
    TangentSpace (𝓡 4) q [⋀^Fin 4]→L[ℝ] ℝ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (1 / (8 * Real.pi^2) : ℝ) •
    (actualAmbientCurvatureFourForm S.completion S.bundle S.ambientReference
      hS.ambient_smooth q.val).compContinuousLinearMap
      (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) q)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model S.bundle.AmbientFiber) := by
  letI := S.completion.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := S.bundle.AmbientFiber)
variable (e : letI := S.completion.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model S.bundle.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The original physical trace coefficient is exactly the same ambient
four-form on the true native inclusion derivatives, at every complement point. -/
theorem physicalTraceCoefficient_eq_fourForm
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    physicalTraceCoefficient S hS e q hqe =
      actualAmbientCurvatureFourForm S.completion S.bundle S.ambientReference hS.ambient_smooth
        q.val (fun i => mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) q
            (ASDGeometry.tangentFrame S.completion q i)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [actualAmbientCurvatureFourForm_apply]
  unfold physicalTraceCoefficient physicalSlot physicalReferenceEndomorphism
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact (actualAmbientCurvatureMatrix_trace_physical S.completion S.bundle e
    S.ambientReference hS.ambient_smooth hS.ambient_su2 q.val hqe _ _ _ _).symm

/-- The normalization is the literal original 1/(8*pi²), on the SAME
native tangent frame used by the physical kappa density. -/
theorem physicalC2FourForm_nativeFrame
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet) :
    physicalC2FourForm S hS q (ASDGeometry.tangentFrame S.completion q) =
      physicalTraceCoefficient S hS e q hqe / (8 * Real.pi^2) := by
  unfold physicalC2FourForm
  simp only [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, Function.comp_def]
  rw [physicalTraceCoefficient_eq_fourForm S hS e q hqe]
  ring

/-- The same actual four-form, divided by the original signed metric
volume, is exactly the physical ambient term in the original kappa formula. -/
theorem physicalC2FourForm_normalized
    (g : ASDGeometry.Metric S.completion)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet) :
    physicalC2FourForm S hS q (ASDGeometry.tangentFrame S.completion q) /
        ASDGeometry.volumeCoefficient S.completion g q =
      physicalTraceCoefficient S hS e q hqe /
        (8 * Real.pi^2 * ASDGeometry.volumeCoefficient S.completion g q) := by
  rw [physicalC2FourForm_nativeFrame S hS e q hqe]
  exact div_div _ _ _

/-- This directly connects the original reference-curvature interface to
the actual four-form already used by native four-dimensional transgression. -/
theorem represented_reference_kappa_eq_nativeFourForm
    (g : ASDGeometry.Metric S.completion)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∈ S.normalReduction.neighborhood) :
    ASDClosedGraph.curvatureKappaDensity S.bundle g F q =
      physicalC2FourForm S hS q (ASDGeometry.tangentFrame S.completion q) /
          ASDGeometry.volumeCoefficient S.completion g q -
        (omega / Real.pi) * (projectedMixedCoefficient S hS e q hqe hq /
          ASDGeometry.volumeCoefficient S.completion g q) -
        omega^2 * (thomSquareCoefficient S q /
          ASDGeometry.volumeCoefficient S.completion g q) := by
  rw [physicalC2FourForm_normalized S hS e g q hqe]
  exact represented_reference_kappaDensity S hS e g F hF q hqe hq

#print axioms physicalTraceCoefficient_eq_fourForm
#print axioms physicalC2FourForm_nativeFrame
#print axioms physicalC2FourForm_normalized
#print axioms represented_reference_kappa_eq_nativeFourForm
end KnotHolonomy.ContractRevision20261029.ActualPhysicalFourFormNormalization
end
