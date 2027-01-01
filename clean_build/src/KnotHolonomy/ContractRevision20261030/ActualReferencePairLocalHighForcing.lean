import KnotHolonomy.ContractRevision20261030.ActualReferencePairCoupledLowerMatrix
import KnotHolonomy.ContractRevision20261030.ActualHighTargetLocalForcingRows

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Minimal actual caller of the coupled finite-order gain. If the SAME
original pair output is J y for y in the original genuine high target,
the SAME canonical H0 pair-value rows have local order ell+1 for every
ell <= m-1. No high regularity of the value or the complete corrected
source is assumed. The original Regular profile and realization of D0
are retained.

Q is chosen from the fixed geometry/center/order before D0, its pair x,
and y. Normal Q is a neighborhood in the FULL original cover and may
cross the axis. Corrected-source replacement is used only on each
test's compact tsupport; no global equality of source totalizations is
asserted. Global jet bounds or high-core admission are not claimed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairLocalHighForcing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (LocallyL2)
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261021.ASDDomains (coefficientDimension)
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029
open ActualNormalCoulombCoefficients ActualNormalScalarUnitComparison ActualNormalFrozenScalarUnits
open ActualOrdinaryCoulombCoefficients ActualOrdinaryLowerRows ActualOrdinaryRowFormalIdentification
open ActualFormalTransposeFiniteFlux ActualSignedNormalFiniteFlux ActualSignedOrdinaryFiniteFlux
open ActualOffAxisCoulombLocalGain
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualReferencePairNormalWeak ActualReferencePairOrdinaryWeak
open ActualReferencePairNormalLocalH1 ActualReferencePairOrdinaryLocalH1
open ActualReferencePairLogRows ActualReferencePairCoupledLowerMatrix
open ActualCoulombCoupledLowerGain ActualHighTargetLocalForcingRows

/-- Only the compact test product is compared globally. The source
functions need agree only almost everywhere on this test's support. -/
private theorem compact_test_integral_congr
    (F G test : Model 4 → ℝ) (hc : HasCompactSupport test)
    (he : F =ᵐ[volume.restrict (tsupport test)] G) :
    (∫ z, F z*test z) = ∫ z, G z*test z := by
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hc.isCompact.measurableSet).mp he] with z hz
  by_cases hzP : z ∈ tsupport test
  · rw [hz hzP]
  · simp only [image_eq_zero_of_notMem_tsupport hzP,mul_zero]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hphi in
theorem actualReferencePairNormal_local_high_of_output
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (ell : ℕ) (hell : ell ≤ S.order-1) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
          actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
          ∀ j out, nativeLocalFourierSobolev Q
            (actualReferencePairNormalValue S hS D0 s z0 x j out) ((ell : ℝ)+1) := by
  let U : Set (Model 4) := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualNormalCoulomb_local_coupled_lower_gain
    S hS s z0 ell U hU (fun _ hz => hz) hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 x y hout
  let L := actualReferencePairNormalCoupledLowerMatrix S hS hphi s z0
  let F := actualReferencePairNormalForcing S hS D0 s z0 x
  let f := actualReferencePairNormalValue S hS D0 s z0 x
  have hF (r : Fin 4) (out : Fin coefficientDimension) :
      nativeLocalFourierSobolev U (F r out) (ell : ℝ) := by
    change nativeLocalFourierSobolev U
      (actualReferencePairNormalForcing S hS D0 s z0 x r out) (ell : ℝ)
    unfold actualReferencePairNormalForcing
    rw [hout]
    exact actualHighTarget_normal_source_localFourier S hS q0 s z0 y ell hell r out
  have hf (j : Fin 4) (out : Fin coefficientDimension) : LocallyL2 U (f j out) :=
    actualReferencePairNormalValue_locallyL2 S hS D0 q0 s z0 x j out
  apply hgain L F f
    (fun r out j input => actualReferencePairNormalCoupledLowerMatrix_contDiffOn
      S hS hphi s z0 r out j input) hF hf
  intro r out test ht hc hsub
  have hsU : tsupport test ⊆ U := fun z hz => (hsub hz).1
  have hsOff : tsupport test ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := by
    intro z hz
    exact actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
      (S.atlas.charts s).chart z (hsub hz).1 (hsub hz).2
  have hflux := finiteFormalTranspose_weak_flux (n := 4)
    (ι := Fin 4 × Fin coefficientDimension) (κ := Fin 4) U hU
    (fun i => actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
    (fun i d => actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out i.1 i.2 d)
    (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
    (fun i => actualReferencePairNormalValue S hS D0 s z0 x i.1 i.2)
    (fun i => (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out i.1 i.2).continuousOn)
    (fun i => hf i.1 i.2)
    (actualReferencePairNormalSource S hS hphi D0 s z0 x r out)
    (actualReferencePairNormalSource_locallyL2 S hS hphi D0 q0 s z0 x r out)
    (EuclideanSpace.basisFun (Fin 4) ℝ) test ht hc hsU
    (actualReferencePairNormal_compact_test S hS hphi D0 hD0 q0 s z0 hz0 r out
      test ht hc hsOff x)
  rw [actualNormalScalarPrincipal_flux_sum S s z0 r out
    (actualReferencePairNormalValue S hS D0 s z0 x) test] at hflux
  have he : actualReferencePairNormalCorrectedSource S hS hphi D0 s z0 x out r =ᵐ[
      volume.restrict (tsupport test)] coupledLowerSource L F f r out := by
    filter_upwards [actualReferencePairNormalCorrectedSource_coupled_ae S hS hphi
      D0 q0 s z0 hz0 (tsupport test) hc.isCompact hsU x] with z hz
    exact hz r out
  calc
    (∫ z, coupledLowerSource L F f r out z*test z) =
        ∫ z, actualReferencePairNormalCorrectedSource S hS hphi D0 s z0 x out r z*test z :=
      (compact_test_integral_congr _ _ test hc he).symm
    _ = _ := by
      simpa only [actualReferencePairNormalCorrectedSource,Fintype.sum_prod_type,
        actualCoulombLocalFlux,actualCoulombFluxDirections,f] using hflux

include hphi in
theorem actualReferencePairOrdinary_local_high_of_output
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (ell : ℕ) (hell : ell ≤ S.order-1) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
      Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
          actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
          ∀ j out, nativeLocalFourierSobolev Q
            (actualReferencePairOrdinaryValue S hS D0 q z0 x j out) ((ell : ℝ)+1) := by
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
  have hU : IsOpen U := nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualOrdinaryCoulomb_local_coupled_lower_gain
    S.completion S.metricData.metric q z0 ell U hU (fun _ hz => hz.1) hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 x y hout
  let L := actualReferencePairOrdinaryCoupledLowerMatrix S q z0
  let F := actualReferencePairOrdinaryForcing S hS D0 q z0 x
  let f := actualReferencePairOrdinaryValue S hS D0 q z0 x
  have hF (r : Fin 4) (out : Fin coefficientDimension) :
      nativeLocalFourierSobolev U (F r out) (ell : ℝ) := by
    change nativeLocalFourierSobolev U
      (actualReferencePairOrdinaryForcing S hS D0 q z0 x r out) (ell : ℝ)
    unfold actualReferencePairOrdinaryForcing
    rw [hout]
    exact actualHighTarget_ordinary_source_localFourier S hS q z0 y ell hell r out
  have hf (j : Fin 4) (out : Fin coefficientDimension) : LocallyL2 U (f j out) :=
    actualReferencePairOrdinaryValue_locallyL2 S hS D0 q z0 x j out
  apply hgain L F f
    (fun r out j input => actualReferencePairOrdinaryCoupledLowerMatrix_contDiffOn
      S hphi q z0 r out j input) hF hf
  intro r out test ht hc hsub
  have hflux := finiteFormalTranspose_weak_flux (n := 4)
    (ι := Fin 4 × Fin coefficientDimension) (κ := Fin 4) U hU
    (fun i => actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
    (fun i d => actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out i.1 i.2 d)
    (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
    (fun i => actualReferencePairOrdinaryValue S hS D0 q z0 x i.1 i.2)
    (fun i => (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out i.1 i.2).continuousOn)
    (fun i => hf i.1 i.2)
    (actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out)
    (actualReferencePairOrdinarySource_locallyL2 S hS hphi D0 q z0 x r out)
    (EuclideanSpace.basisFun (Fin 4) ℝ) test ht hc hsub
    (actualReferencePairOrdinary_compact_test S hS hphi D0 hD0 q z0 hz0.1 r out
      test ht hc hsub x)
  rw [actualOrdinaryScalarPrincipal_flux_sum S q z0 r out
    (actualReferencePairOrdinaryValue S hS D0 q z0 x) test] at hflux
  have he : actualReferencePairOrdinaryCorrectedSource S hS hphi D0 q z0 x out r =ᵐ[
      volume.restrict (tsupport test)] coupledLowerSource L F f r out := by
    filter_upwards [ae_restrict_of_ae
      (actualReferencePairOrdinaryCorrectedSource_coupled_ae S hS hphi D0 q z0 hz0.1 x),
      ae_restrict_mem hc.isCompact.measurableSet] with z hz hzP
    exact hz (hsub hzP) r out
  calc
    (∫ z, coupledLowerSource L F f r out z*test z) =
        ∫ z, actualReferencePairOrdinaryCorrectedSource S hS hphi D0 q z0 x out r z*test z :=
      (compact_test_integral_congr _ _ test hc he).symm
    _ = _ := by
      simpa only [actualReferencePairOrdinaryCorrectedSource,Fintype.sum_prod_type,
        actualCoulombLocalFlux,actualCoulombFluxDirections,f] using hflux

#print axioms actualReferencePairNormal_local_high_of_output
#print axioms actualReferencePairOrdinary_local_high_of_output
end KnotHolonomy.ContractRevision20261030.ActualReferencePairLocalHighForcing
end
