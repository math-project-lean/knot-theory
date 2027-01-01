import KnotHolonomy.ContractRevision20261030.ActualOrdinaryAnnihilatorScalarFlux
import KnotHolonomy.ContractRevision20261030.ActualCoulombTransposeLocalGain

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual original-core annihilator now supplies the hypotheses of the
already checked transpose local gain. The smaller patch is selected by
the original geometry before D0, y, or a coefficient index. The analytic
transpose changes the Fourier sign, not the physical orientation or
the prescribed scalar/SD target. No adjoint-domain equality is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceOrdinaryAdjointLocalH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open NativeFourierRegularity
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryCoulombCoefficients ActualCoulombCoordinateSymbol ActualOffAxisCoulombLocalGain
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualRegularBackgroundDifference ActualReferenceCorePhysicalPairing
open ActualOrdinaryAdjointScalarData ActualOrdinaryAnnihilatorScalarFlux ActualCoulombTransposeLocalGain

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

include hS hphi in
theorem exists_actualReferenceAnnihilatorOrdinaryLocalH1
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
      Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (y : actualAuxiliaryTarget S), actualReferenceCoreOutputAnnihilator S D0 y →
        ∀ (out : Fin ASDDomains.coefficientDimension) (r : Fin 4),
          nativeLocalFourierSobolev Q
            (actualReferenceOrdinaryAdjointValue S hS q z0 y out r) 1 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  let sigma := nativeScalarOrientationSign (nativeComplementOrientationCoefficient S.completion q z0)
  have hsigma : sigma = 1 ∨ sigma = -1 := by
    dsimp only [sigma,nativeScalarOrientationSign]
    split <;> simp
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualOffAxisCoulomb_transpose_local_gain_one
    (nativeFrozenMetricFourierFrame S.completion S.metricData.metric q z0 hz0.1)
    sigma hsigma U (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q)
    (actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0)
    (fun r j d => (actualOrdinaryCoulombCoefficient_contDiffOn S.completion
      S.metricData.metric q z0 r j d).mono (fun _ hz => hz.1)) z0 hz0
    (actualOrdinaryCoulombCoefficient_self S.completion S.metricData.metric q z0 hz0.1)
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 y hy out
  have hL2 := actualReferenceOrdinaryAdjoint_value_source_locallyL2 S hS hphi q z0 hz0.1 y out
  apply hgain (actualReferenceOrdinaryAdjointValue S hS q z0 y out)
    (actualReferenceOrdinaryAdjointSource S hS hphi q z0 y out) hL2.1 hL2.2
  intro r test ht hc hsub
  exact actualReferenceOrdinaryAdjoint_flux S hS hphi D0 hD0 y hy q z0 hz0.1
    out r test ht hc (hsub.trans inter_subset_left)

#print axioms exists_actualReferenceAnnihilatorOrdinaryLocalH1
end KnotHolonomy.ContractRevision20261030.ActualReferenceOrdinaryAdjointLocalH1
end
