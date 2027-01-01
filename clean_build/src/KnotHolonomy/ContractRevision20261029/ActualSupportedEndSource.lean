import KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension

/-! The ENTIRE original maximal source chi' u + c chi w, in the SAME
physical scalar and selfdual target, with global unweighted L2. Its scalar
component is retained, and no rough derivative or Fredholm conclusion is
assumed to obtain these source tensors. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualSupportedEndSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open ActualEndSuspensionL2 ActualEndTargetTensor ActualEndSignedL2Readback ActualSupportedEndSuspension

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualSignedEndSourceCoordinates (c : ℝ) (side : Bool)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) : RealForm :=
  actualScalarSignCoordinates c
    (actualConeProductSource (ASDGeometry.endKnot (K := K) side) u w chi chiTime c (p.1,p.2.val))

def actualSignedEndScalarSource (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ) :
    CovariantTensor S.bundle 0 :=
  actualEndTailZeroExtension S side (actualEndTargetScalarTensor S side anchor
    (actualSignedEndSourceCoordinates c side u w chi chiTime))

def actualSignedEndTwoSource (c : ℝ) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ) :
    CovariantTensor S.bundle 2 :=
  actualEndTailZeroExtension S side (actualEndTargetTwoTensor S z₀ side anchor
    (actualSignedEndSourceCoordinates c side u w chi chiTime))

theorem actualSignedEndSource_global_L2 (hS : S.GeometryConditions) (hnu : 0 < nu)
    (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hsupp : HasCompactSupport chi) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualSignedEndScalarSource S c side anchor u w chi chiTime)) 2 S.measure ∧
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualSignedEndTwoSource S c z₀ side anchor u w chi chiTime)) 2 S.measure := by
  have hm := actualConeProductSource_memLp (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hnu) u w chi chiTime hchi hchiTime hsupp c
  have hp : MemLp (fun p : NativeEndProduct K side =>
      actualConeProductSource (ASDGeometry.endKnot (K := K) side) u w chi chiTime c (p.1,p.2.val)) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    (hm.mono_measure (Measure.prod_mono (le_refl _)
      (Measure.restrict_le_self (s := Ioi (1 : ℝ))))).comp_measurePreserving
        (actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side)
  have hs := actualEndTargetTensors_memLp S hS hnu z₀ side anchor _
    (actualScalarSignCoordinates_memLp _ c hc hp)
  exact ⟨actualEndTailZeroExtension_memLp S side _ hs.1,
    actualEndTailZeroExtension_memLp S side _ hs.2⟩

/-- The supported source retains the SAME actual scalar and two-tensor
values at every tail point, before quotienting by AE equality. -/
theorem actualSignedEndSource_atPoint (c : ℝ) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualSignedEndScalarSource S c side anchor u w chi chiTime (nativeProductEndPoint S.completion side p) =
      actualEndTargetScalarTensor S side anchor (actualSignedEndSourceCoordinates c side u w chi chiTime)
        (nativeProductEndPoint S.completion side p) ∧
    actualSignedEndTwoSource S c z₀ side anchor u w chi chiTime (nativeProductEndPoint S.completion side p) =
      actualEndTargetTwoTensor S z₀ side anchor (actualSignedEndSourceCoordinates c side u w chi chiTime)
        (nativeProductEndPoint S.completion side p) :=
  ⟨actualEndTailZeroExtension_atPoint S side _ p ht,
    actualEndTailZeroExtension_atPoint S side _ p ht⟩

#print axioms actualSignedEndSource_global_L2
#print axioms actualSignedEndSource_atPoint
end KnotHolonomy.ContractRevision20261029.ActualSupportedEndSource
end
