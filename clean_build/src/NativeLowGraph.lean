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
import MinimalGraph

/-! The zeroth order graph completion of the actual I13 normalized
reference operator on the original channel. Its zero-order spaces
are the literal native source and the genuine two-slot target. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Knot036.NativeGraph
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
open P053N12OriginalChannelDifferential
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
universe u v
variable (A : OriginalNativeAnalyticChannel.{u,v})
  (B : NativeAdjointLaws A.atlas A.atlasLaws A.colour A.adjoint)

def rhs : A.SourceCore →ₗ[ℝ] A.TargetSpace 0 := (targetInsertionLinear A 0).comp (nativeCore A B)
abbrev source := Minimal.graph (sourceInsertionLinear A 0) (rhs A B)
def insert : A.SourceCore →ₗ[ℝ] source A B :=
  Minimal.embed (sourceInsertionLinear A 0) (rhs A B)
def value : source A B →L[ℝ] A.SourceSpace 0 :=
  Minimal.value (sourceInsertionLinear A 0) (rhs A B)
def output : source A B →L[ℝ] A.TargetSpace 0 :=
  Minimal.output (sourceInsertionLinear A 0) (rhs A B)

theorem complete : CompleteSpace (source A B) :=
  Minimal.complete (sourceInsertionLinear A 0) (rhs A B)

theorem graph_dense : DenseRange (insert A B) :=
  Minimal.dense (sourceInsertionLinear A 0) (rhs A B)

theorem value_core (a : A.SourceCore) :
    value A B (insert A B a) = A.sourceInsertion 0 a := rfl

theorem output_core (a : A.SourceCore) :
    output A B (insert A B a) = A.targetInsertion 0 (nativeCore A B a) := rfl

theorem value_dense : DenseRange (value A B) := by
  intro x
  refine closure_mono ?_ (sourceInsertion_denseRange A 0 x)
  rintro _ ⟨a,rfl⟩
  exact ⟨insert A B a,rfl⟩

theorem graph_control (x : source A B) :
    ‖x‖ ≤ ‖value A B x‖ + ‖output A B x‖ :=
  Minimal.control _ _ x

theorem core_norm (a : A.SourceCore) :
    ‖insert A B a‖^2 = ‖A.sourceInsertion 0 a‖^2 + ‖A.targetInsertion 0 (nativeCore A B a)‖^2 :=
  Minimal.norm_sq (sourceInsertionLinear A 0) (rhs A B) (insert A B a)

#print axioms complete
#print axioms graph_dense
#print axioms graph_control
#print axioms core_norm
#print axioms value_dense
#print axioms output_core
end Knot036.NativeGraph
end
