import I07NativeContractionGerm
import I07OriginalActualAdjointApplication
import I07OriginalLocalWeight

/-! Actual projection-weight application on the literal original atlas.
The full-cover weight lift and the I06 projected weight agree as germs;
therefore their complete weighted covariant contractions agree, including
all derivatives of the original weight. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalProjectionWeightApplication
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open I07OriginalLocalAtlas I07OriginalLocalWeight I07OriginalCoverTransportReadback
open I07NativeCovariantCoefficients I07NativeContractionGerm
open I07OriginalActualAdjointApplication

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem projectionWeight_germ (i : (atlas S s).Chart) (x : Model 4)
    (hx : x ∈ (atlas S s).domain i) :
    I07NativeI06Coefficients.weightOnChart (originalWeight S hphi s) i =ᶠ[𝓝 x]
      I07OriginalCoverWeight.weight S hphi s :=
  Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨(atlas S s).domain i, ((atlas S s).domain_open i).mem_nhds hx,
      fun y hy => weight_projection S hphi s i y hy⟩

theorem weightedProjectedContraction_eq_coverWeight
    (i : (atlas S s).Chart) (u : Model 4 → RawTarget 4 AdjointModel)
    (x : Model 4) (hx : x ∈ (atlas S s).domain i) :
    I07NativeI06Coefficients.weightOnChart (originalWeight S hphi s) i x •
      nativeContraction (I07OriginalLocalAdjoint.adjoint S s) (referenceConnection S s hS)
        (I07OriginalLocalMetric.metric S s hS) i
        (fun y => (I07NativeI06Coefficients.weightOnChart (originalWeight S hphi s) i y)⁻¹ • u y) x =
      I07OriginalCoverWeight.weight S hphi s x •
      nativeContraction (I07OriginalLocalAdjoint.adjoint S s) (referenceConnection S s hS)
        (I07OriginalLocalMetric.metric S s hS) i
        (fun y => (I07OriginalCoverWeight.weight S hphi s y)⁻¹ • u y) x :=
  weightedContraction_congr_germ (I07OriginalLocalAdjoint.adjoint S s)
    (referenceConnection S s hS) (I07OriginalLocalMetric.metric S s hS) i
    (projectionWeight_germ S s hphi i x hx) Filter.EventuallyEq.rfl

theorem actualProjectionWeightedContraction_physical_readback
    (q₀ : ASDGeometry.Complement S.completion)
    (f0 : CovariantTensor S.bundle 0) (F : CovariantTensor S.bundle 2)
    (u : Model 4 → RawTarget 4 AdjointModel)
    (hf : ContDiffOn ℝ ∞ (fun y => scalarTensor (u y)) ((atlas S s).domain ()))
    (hU : ContDiffOn ℝ ∞ (fun y => formTensor (u y)) ((atlas S s).domain ()))
    (hflift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      scalarTensor (u z.val) = coverTensorReadout S s f0 z)
    (hFlift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      formTensor (u z.val) = coverTensorReadout S s F z)
    (hf0 : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (S.weight x)⁻¹ • f0 x))
    (hF : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (S.weight x)⁻¹ • F x))
    (i : (atlas S s).Chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    I07NativeI06Coefficients.weightOnChart (I07OriginalLocalWeight.originalWeight S hphi s) i z.val •
      nativeContraction (I07OriginalLocalAdjoint.adjoint S s) (referenceConnection S s hS)
        (I07OriginalLocalMetric.metric S s hS) i
        (fun y => (I07NativeI06Coefficients.weightOnChart (I07OriginalLocalWeight.originalWeight S hphi s) i y)⁻¹ • u y) z.val =
      coverTensorReadout S s (originalWeightedAdjointTensor S f0 F hf0 hF) z := by
  rw [weightedProjectedContraction_eq_coverWeight S hS s hphi i u z.val z.property.1]
  exact actualWeightedContraction_physical_readback S hS s hphi q₀
    f0 F u hf hU hflift hFlift hf0 hF i z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalProjectionWeightApplication

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalProjectionWeightApplication
#print axioms actualProjectionWeightedContraction_physical_readback
