import KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity
import KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
import KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverContinuousTensor
import KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation

/-!
The genuine relative trace three-form on the full original normal cover.
Its continuity is DERIVED from the original connection and curvature
representatives and the original reference connection.  Its a.e. equality
with the canonical original cover tensors is proved, not made an input.
No continuity of the separate canonical first derivative is required.
Spatial exterior differentiation and global Stokes remain separate duties.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualCoverRelativeThreeForm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation
open KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionThreeForm
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity

theorem nativeAlternatingProjection_continuous
    {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Continuous (nativeAlternatingProjection (X := X) (W := W)) := by
  apply ContinuousAlternatingMap.isEmbedding_toContinuousMultilinearMap.continuous_iff.mpr
  exact nativeTwoModelAlternation_continuous

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- This is the same algebraic expression on the literal original cover
zero jet, actual curvature and recovered original reference curvature. -/
def canonicalCoverRelativeThreeForm
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z : Model 4) : Model 4 [⋀^Fin 3]→L[ℝ] ℝ :=
  curvatureRelativeThreeForm SU2Model
    (canonicalCoverTensor S hS s 1 (S.order - 1) u.val 0 z)
    (nativeAlternatingProjection (actualCoverCurvature S hS s u z))
    (nativeAlternatingProjection
      (recoveredCoverTensor (referenceCoverCoefficients S hS s) z))

/-- One full-source continuous representative of precisely that class. -/
def actualCoverRelativeThreeForm
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z : Model 4) : Model 4 [⋀^Fin 3]→L[ℝ] ℝ :=
  curvatureRelativeThreeForm SU2Model
    (actualConnectionCoverContinuousTensor S hS s u.val z)
    (nativeAlternatingProjection (actualNormalCurvature S hS u s z))
    (nativeAlternatingProjection
      (recoveredCoverTensor (referenceCoverCoefficients S hS s) z))

theorem actualCoverRelativeThreeForm_continuousOn
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ContinuousOn (actualCoverRelativeThreeForm S hS s u)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  have ha := actualConnectionCoverContinuousTensor_continuousOn S hS s u.val
  have hF := nativeAlternatingProjection_continuous.comp_continuousOn
    (actualCoverContinuousTensor_continuousOn S hS
      (nativeOriginalComplementAnchor S.completion) s u)
  have hR := nativeAlternatingProjection_continuous.comp_continuousOn
    (referenceCoverTensor_contDiffOn S hS s).continuousOn
  exact ((traceOneTwoWedge_continuous SU2Model).comp_continuousOn
    (ha.prodMk (hF.add hR))).sub
    (((traceOneTwoWedge_continuous SU2Model).comp_continuousOn
      (ha.prodMk ((connectionCommutator_continuous SU2Model).comp_continuousOn ha))).const_smul
        (1 / 3 : ℝ))

/-- The same canonical full-cover three-form is represented a.e.; no
choice of a new physical curvature or connection appears here. -/
theorem actualCoverRelativeThreeForm_ae
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    canonicalCoverRelativeThreeForm S hS s u =ᵐ[
      volume.restrict (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)]
        actualCoverRelativeThreeForm S hS s u := by
  filter_upwards [actualConnectionCoverContinuousTensor_ae S hS s u.val,
    actualCoverContinuousTensor_ae S hS
      (nativeOriginalComplementAnchor S.completion) s u] with z ha hF
  simp only [canonicalCoverRelativeThreeForm, actualCoverRelativeThreeForm,
    actualNormalCurvature, ha, hF]

/-- In particular every fixed coefficient is continuous right across the
original codimension-two axis.  The exact axis values are fixed by the
same original a.e. class. -/
theorem actualCoverRelativeThreeForm_evaluation_continuousOn
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (w : Fin 3 → Model 4) :
    ContinuousOn (fun z => actualCoverRelativeThreeForm S hS s u z w)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  (continuous_eval_const w).comp_continuousOn
    (actualCoverRelativeThreeForm_continuousOn S hS s u)

#print axioms actualCoverRelativeThreeForm_continuousOn
#print axioms actualCoverRelativeThreeForm_ae
#print axioms actualCoverRelativeThreeForm_evaluation_continuousOn
end KnotHolonomy.ContractRevision20261029.ActualCoverRelativeThreeForm
end
