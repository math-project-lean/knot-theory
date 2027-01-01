import KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P043OriginalProductCores
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalActualChannels
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037IncomingSourceOrientation
import P037OriginalCalibratedCopyData
import P037OutgoingSourceOrientation
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053E29OriginalLocalCore
import P053E29OriginalRestrictedCore
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex

/-! Use the original unaltered retained cores. They feed the actual
low-order pair and the genuine zero-jet target, not new completions
defined by a norm on an arbitrary core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 550000
set_option linter.unusedSectionVars false
namespace Knot036.Retained
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open P036OriginalTargetDensity P043OriginalProductCores
attribute [local instance] originalA07Add originalA07Module

universe u v w
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)

def src : OriginalCore S 1 R1 →ₗ[ℝ] actualReferencePairSpace S D0 :=
  (actualReferenceHighToPair S D0).toLinearMap.comp (retainedSourceCoreMap S hS R1)

def tgt : Analytic.A07.targetCore S hS R0 Ra →ₗ[ℝ] actualAuxiliaryTarget S :=
  (actualHighToBaseTarget S).toLinearMap.comp (Analytic.A07.coreMap S hS R0 Ra R2)

theorem src_dense : DenseRange (src S hS R1 D0) :=
  (actualReferenceHighToPair_dense S D0).comp (retainedSourceCoreMap_denseRange S hS R1)
    (actualReferenceHighToPair S D0).continuous

theorem tgt_dense : DenseRange (tgt S hS R0 Ra R2) :=
  (actualHighToBaseTarget_dense S).comp (Analytic.A11.coreMap_denseRange S hS R0 Ra R2)
    (actualHighToBaseTarget S).continuous

theorem src_value (a : OriginalCore S 1 R1) :
    actualReferencePairValue S D0 (src S hS R1 D0 a) =
      actualReferenceSourceZeroReadout S (retainedSourceCoreMap S hS R1 a) := rfl

theorem src_output (a : OriginalCore S 1 R1) :
    actualReferencePairOutput S D0 (src S hS R1 D0 a) =
      actualHighToBaseTarget S (D0 (retainedSourceCoreMap S hS R1 a)) := rfl

#print axioms src_dense
#print axioms tgt_dense
#print axioms src_value
#print axioms src_output
end Knot036.Retained
end
