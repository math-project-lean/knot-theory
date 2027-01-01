import KnotHolonomy.ContractRevision20261030.ActualNormalAnnihilatorScalarFlux
import KnotHolonomy.ContractRevision20261030.ActualCoulombTransposeLocalGain

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original-core annihilator supplies local H1 for its actual dual
normal coordinates, including the axis. Geometry chooses the smaller
patch before the field. The source and weak equation are derived from
the same genuine scalar/SD target and its actual weighted logarithmic
adjoint source; neither is a new input assumption.

The verified pair-adjoint-kernel criterion is exactly the core
annihilator used below. This local result is not a global adjoint-domain
identification, a base Fredholm proof, or an index formula.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceNormalAdjointLocalH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalFullCoverOrientation NativeFourierRegularity
open KnotHolonomy.ContractRevision20261029
open ActualNormalCoulombCoefficients ActualCoulombCoordinateSymbol
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualRegularBackgroundDifference ActualReferenceCorePhysicalPairing
open ActualNormalAdjointScalarData ActualNormalAnnihilatorScalarFlux ActualCoulombTransposeLocalGain

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
theorem exists_actualReferenceAnnihilatorNormalLocalH1
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (z0 : Model 4) (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (y : actualAuxiliaryTarget S), actualReferenceCoreOutputAnnihilator S D0 y →
        ∀ (out : Fin ASDDomains.coefficientDimension) (r : Fin 4),
          nativeLocalFourierSobolev Q
            (actualReferenceNormalAdjointValue S hS s z0 y out r) 1 := by
  let sigma := actualNormalFullCoverOrientationSign S.completion nu (S.atlas.charts s).chart z0
  have hsigma : sigma = 1 ∨ sigma = -1 := by
    dsimp only [sigma,actualNormalFullCoverOrientationSign,nativeScalarOrientationSign]
    split <;> simp
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualOffAxisCoulomb_transpose_local_gain_one
    (nativeNormalFrozenMetricFourierFrame S s z0 (hUc hz0)) sigma hsigma U hU
    (actualNormalCoulombCoefficient S s z0)
    (fun r j d => (actualNormalCoulombCoefficient_contDiffOn S hS s z0 r j d).mono hUc)
    z0 hz0 (actualNormalCoulombCoefficient_self S s z0 (hUc hz0))
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 y hy out r
  have hL2 := actualReferenceNormalAdjoint_value_source_locallyL2
    S hS hphi q0 s z0 (hUc hz0) U hUc y out
  exact hgain (actualReferenceNormalAdjointValue S hS s z0 y out)
    (actualReferenceNormalAdjointSource S hS hphi s z0 y out) hL2.1 hL2.2
    (fun j test htest htc hsub => actualReferenceNormalAdjoint_offAxis_flux
      S hS hphi D0 hD0 y hy q0 s z0 (hUc hz0) U hUc out j test htest htc hsub) r

#print axioms exists_actualReferenceAnnihilatorNormalLocalH1
end KnotHolonomy.ContractRevision20261030.ActualReferenceNormalAdjointLocalH1
end
