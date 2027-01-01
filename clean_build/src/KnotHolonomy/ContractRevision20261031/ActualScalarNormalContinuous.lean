import KnotHolonomy.ContractRevision20261031.ActualScalarNormalCoulombGain
import KnotHolonomy.ContractRevision20261031.ActualScalarNormalZeroForcing

set_option synthInstance.maxHeartbeats 1000000

/-!
Assemble the finite scalar H3 representatives in the exact frozen frame.
Only local continuity of the same original scalar suspension is concluded.
No global invariant patch, axis value convention, or higher-order theorem
is required. SOURCE ONLY until matching native and recursive-axiom audit.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualScalarNormalContinuous
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint EndpointIndexContracts
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry NativeFredholm
open NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029
open ActualNormalFrozenScalarUnits ActualNormalCoulombValueL2 ActualSignedNormalCoulombData
open NativeFlatHessianCoreEnergy ActualSupportedEndSuspension
open ActualScalarNormalCoulombGain ActualScalarNormalZeroForcing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- Twelve actual frozen scalar readouts suffice to reconstruct a
continuous representative of the same one-tensor. -/
theorem actual_frozen_H3_tensor_continuous
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (U : Set (Model 4)) (hU : IsOpen U)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hT : ∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev U (actualNormalFrozenScalarCoefficient S s z0 j out T) 3) :
    ∃ G : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
      ContinuousOn G U ∧ T =ᵐ[volume.restrict U] G := by
  classical
  have hrep (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :=
    nativeLocalFourierSobolev_continuous_representative U hU
      (actualNormalFrozenScalarCoefficient S s z0 j out T) 3 (by norm_num) (hT j out)
  choose g hgc hge using hrep
  let G := fun z => ∑ j : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
    g j out z • actualNormalFrozenOneUnit S s z0 j out
  refine ⟨G, ?_, ?_⟩
  · apply continuousOn_finset_sum
    intro j _
    apply continuousOn_finset_sum
    intro out _
    exact (hgc j out).smul continuousOn_const
  · have hall : ∀ᵐ z ∂volume.restrict U, ∀ j out,
        actualNormalFrozenScalarCoefficient S s z0 j out T z = g j out z :=
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (hge j))
    filter_upwards [hall] with z hz
    calc
      T z = ∑ j : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
          actualNormalFrozenScalarCoefficient S s z0 j out T z •
            actualNormalFrozenOneUnit S s z0 j out :=
        actualNormalTensor_frozen_expansion S s z0 hz0 (T z)
      _ = G z := by simp only [hz, G]

/-- The zero-forcing premise of the finite H3 consumer is supplied here
by the same original Hilbert zero, end measure, actual cover and cutoff.
The patch condition is purely geometric and is supplied locally at the
chosen actual surface point in the subsequent consumer. -/
theorem actual_closedKernel_scalar_normal_continuous
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (eta : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)),
        eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker →
        ∀ chi chiTime : ℝ → ℝ,
          (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
          tsupport chi ⊆ Ioi (1 : ℝ) →
          (∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
            z.val ∈ U → ∃ p : NativeEndProduct K side, 1 < p.2.val ∧
              nativeProductEndPoint S.completion side p = coverPoint nu (S.atlas.charts s).chart z ∧
              chiTime p.2.val = 0) →
          ∃ G : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
            ContinuousOn G Q ∧
              nativeNormalTensorPullback S s
                (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor
                  (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) eta)
                  chi) =ᵐ[volume.restrict Q] G := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actual_closedKernel_scalar_normal_H3_of_zero_forcing
    S hS hAb circle0 side anchor s z0 U hU hUc hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro eta heta chi chiTime hchi hct hc hsub hpatch
  have hz := actualSignedEndNormalFourSource_zero_ae S hS s z0 (if side then 1 else -1)
    circle0 side anchor
    (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) eta)
    chi chiTime U hU hUc hpatch
  exact actual_frozen_H3_tensor_continuous S s z0 (hUc hz0) Q hQ _
    (hgain eta heta chi chiTime hchi hct hc hsub hz)

#print axioms actual_frozen_H3_tensor_continuous
#print axioms actual_closedKernel_scalar_normal_continuous
end KnotHolonomy.ContractRevision20261031.ActualScalarNormalContinuous
end
