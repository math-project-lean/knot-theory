import I07ConcreteCoordinateRanks
import I07OriginalElectricTargetFrame
import I07ConstructedFrameRegularity
import I07ConstructedInverseSmoothness
import I07OriginalLocalCoefficientApplication

/-! Concrete input and output frames for the same original I06 chart.
Both ranks are twelve, and the exact inverse-frame columns are regular by
the original smooth Hodge projection. No free frame premise remains. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConcreteOriginalFrames
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open I07OriginalLocalAtlas I07ConcreteCoordinateRanks
open I07OriginalElectricTargetFrame I07SameTargetFrameInverse

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)
  (hS : S.GeometryConditions)

local instance originalBaseT2 : T2Space (Base S s) := by
  let _ := S.completion.ambientT2
  infer_instance

def fs (i : (atlas S s).Chart) (_x : (atlas S s).domain i) :
    NativeOrdered 4 1 AdjointModel ≃L[ℝ] Coordinates := sourceFrame

def ft (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    Fibre S s hS i x ≃L[ℝ] Coordinates :=
  (targetElectricEquiv S s hS i x).trans targetComponentFrame

abbrev actual := I07OriginalLocalCoefficientApplication.actualI06 S s hS
  (fun _ => 12) (fun _ => 12) (fs S s) (ft S s hS)

theorem source_fibre_rank :
    Module.finrank ℝ (NativeOrdered 4 1 AdjointModel) = 12 := source_rank

theorem target_fibre_rank (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    Module.finrank ℝ (Fibre S s hS i x) = 12 := by
  rw [(targetElectricEquiv S s hS i x).toLinearEquiv.finrank_eq]
  exact target_components_rank

theorem actual_ranks (i : (atlas S s).Chart) :
    (actual S s hS).sourceDimension i = 12 ∧
    (actual S s hS).targetDimension i = 12 := ⟨rfl, rfl⟩

def rawReadout : (AdjointModel × NativeAlternating 4 2 AdjointModel) →L[ℝ] Coordinates :=
  targetComponentFrame.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ AdjointModel (NativeAlternating 4 2 AdjointModel)).prod
      ((I07ElectricSelfDualAlgebra.electric AdjointModel).comp
        (ContinuousLinearMap.snd ℝ AdjointModel (NativeAlternating 4 2 AdjointModel))))

theorem ft_readout (i : (atlas S s).Chart) (x : (atlas S s).domain i)
    (v : Fibre S s hS i x) :
    (actual S s hS).targetFrame i x v =
      rawReadout (I07I06FibreMaps.forgetTarget
        (H := I07OriginalLocalHodge.hodge S s hS)
        (g := I07OriginalLocalMetric.metric S s hS)
        (B := I07OriginalLocalAdjoint.adjoint S s) i x v) := rfl

theorem inverse_columns (i : (atlas S s).Chart) (x : (atlas S s).domain i)
    (j : Fin 12) :
    DifferentiableAt ℝ
      (fun y => readout (actual S s hS) i x y (coordinateVector 12 j)) x.val :=
  I07ConstructedFrameRegularity.columns_of_fixed_readout
    (actual S s hS) i x rawReadout (ft_readout S s hS i) j

theorem targetInverse_differentiable (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    DifferentiableAt ℝ (I07I06FibreMaps.targetInverse (actual S s hS) i) x.val :=
  targetInverse_differentiableAt_of_readout_columns
    (actual S s hS) i x (inverse_columns S s hS i x)

theorem targetInverse_smooth (i : (atlas S s).Chart) :
    ContDiffOn ℝ ∞ (I07I06FibreMaps.targetInverse (actual S s hS) i)
      ((atlas S s).domain i) :=
  I07ConstructedInverseSmoothness.targetInverse_contDiffOn_of_fixed_readout
    (actual S s hS) i rawReadout (ft_readout S s hS i)

theorem ft_left_inverse (i : (atlas S s).Chart) (x : (atlas S s).domain i)
    (v : Fibre S s hS i x) : (ft S s hS i x).symm (ft S s hS i x v) = v :=
  (ft S s hS i x).symm_apply_apply v

theorem ft_right_inverse (i : (atlas S s).Chart) (x : (atlas S s).domain i)
    (v : Coordinates) : ft S s hS i x ((ft S s hS i x).symm v) = v :=
  (ft S s hS i x).apply_symm_apply v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConcreteOriginalFrames
