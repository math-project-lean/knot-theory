import KnotHolonomy.ContractRevision20261030.ActualCompactOffAxisCore
import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTestJets
import KnotHolonomy.ContractRevision20261021.ASDLinearization

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual off-axis normal test construction, admitted to the SAME
original order-m core. The compact carrier is the actual physical image
of the test support. No end-tail condition is imposed: only an actual
off-axis normal point is needed. The original reference/Levi-Civita first
jet is retained on the constructed patch.

This supplies tests for the actual core-output annihilator. It does not
assume or assert the weak transpose equation, its physical normalization,
H1 regularity, any maximal-domain equality, or Fredholmness.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualNormalOriginalCoreTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeOrbifoldBaseDifferential
open NativeCoverCoordinateDifferential NativeCanonicalNormalTensor NativeContinuousTensorNormalLift
open NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly
open KnotHolonomy.ContractRevision20261029
open ActualFixedChartModelTests ActualNormalCoordinateLocalInverse ActualNormalTestPushforward
open ActualNormalPhysicalTestJets
open KnotHolonomy.ContractRevision20261030.ActualCompactOffAxisCore

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

/-- Geometry chooses the sheet before the test. Every resulting physical
test is a member of the original m-core, including its axis condition. -/
theorem exists_actualNormalOriginalCoreTests
    (s : Completion.Surface disk)
    (z₀ : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ z₀.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∃ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order,
          let C := (coverBaseExtension S.bundle (S.atlas.charts s)
            (coverPoint nu (S.atlas.charts s).chart z₀)) '' tsupport T
          IsCompact C ∧ (∀ x ∉ C, b.val.val x = 0) ∧
          ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
            z.val ∈ U →
              nativeNormalTensorPullback S s b.val.val z.val = T z.val ∧
              nativeNormalTensorPullback S s
                (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
                  b.val.val b.val.property.1) z.val =
                actualReferenceCoverCovariantTensor S hS s T z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q := coverPoint nu (S.atlas.charts s).chart z₀
  obtain ⟨e,he,hz₀,hes,hetest⟩ := exists_actualNormalSmoothTestModel S hS s z₀
  let O := nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q
  have hO : IsOpen O :=
    nativeTensorChartBase_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q
  have hqO : q ∈ O :=
    nativeTensorChartBase_self (n := 4) AdjointModel (V := Fiber S.bundle) q
  obtain ⟨psi,_,hpsiO⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
    (hO.mem_nhds hqO)
  obtain ⟨V,hVone,hV,hqV⟩ := mem_nhds_iff.mp psi.eventuallyEq_one
  let base := coverBaseExtension S.bundle (S.atlas.charts s) q
  have hbase : ContinuousOn base e.source := by
    intro z hz
    exact (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q
      ⟨z,(hes hz).1⟩).continuousAt.continuousWithinAt
  let U := e.source ∩ base ⁻¹' V
  have hU : IsOpen U := hbase.isOpen_inter_preimage e.open_source hV
  have hzU : z₀.val ∈ U := by
    refine ⟨hz₀,?_⟩
    change base z₀.val ∈ V
    rw [show base z₀.val = q from coverBaseExtension_apply S.bundle (S.atlas.charts s) q z₀]
    exact hqV
  have hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    fun z hz => (hes hz.1).1
  have hbone (z : Model 4) (hz : z ∈ U) : psi (base z) = 1 := hVone hz.2
  refine ⟨U,hU,hzU,hUoff,?_⟩
  intro T hT hTc hTs
  obtain ⟨F,hF,_hFc,_hFtarget,hFsupport,hFread⟩ :=
    hetest 1 T hT hTc (fun z hz => (hTs hz).1)
  let a := actualFixedChartModelTest S q F psi
  have ha : SmoothTensor AdjointModel a :=
    actualFixedChartModelTest_smooth S q F hF psi psi.contMDiff hpsiO
  let C := base '' tsupport T
  have hCc : IsCompact C := hTc.isCompact.image_of_continuousOn
    (hbase.mono (fun z hz => (hTs hz).1))
  have hzero (x : ASDGeometry.Complement S.completion) (hx : x ∉ C) : a x = 0 := by
    by_cases hxs : x ∈ tsupport (fun x => psi x)
    · have hxbase := hpsiO hxs
      have hFzero : F (extChartAt (𝓡 4) q x) = 0 := by
        by_contra hFnz
        obtain ⟨z,hz,hzeq⟩ := hFsupport (subset_tsupport F hFnz)
        have hzbase := (hes (hTs hz).1).2
        have hbx : base z = x := by
          apply (extChartAt (𝓡 4) q).injOn hzbase.1 hxbase.1
          change coverCoordinates S.bundle (S.atlas.charts s) q z = _
          rw [←he]
          exact hzeq
        exact hx ⟨z,hz,hbx⟩
      apply ContinuousMultilinearMap.ext
      intro v
      change psi x • (trivializationAt AdjointModel (Fiber S.bundle) q).symmL ℝ x
        (nativeScalarChartModel AdjointModel ASDDomains.coefficientBasis
          (actualModelTestCoefficients F) (extChartAt (𝓡 4) q x)
          (fun j => (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).continuousLinearMapAt ℝ x
            (v j))) = 0
      rw [actualModelTestCoefficients_reconstruct,hFzero]
      simp
    · exact actualFixedChartModelTest_zero S q x F psi hxs
  have hread (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (hz : z.val ∈ U) : nativeNormalTensorPullback S s a z.val = T z.val := by
    have hzbase : coverPoint nu (S.atlas.charts s).chart z ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q := by
      have hh := (hes hz.1).2
      rwa [mem_preimage,coverBaseExtension_apply S.bundle (S.atlas.charts s) q z] at hh
    have hpsiz : psi (coverPoint nu (S.atlas.charts s).chart z) = 1 := by
      have hh := hbone z.val hz
      rwa [show base z.val = coverPoint nu (S.atlas.charts s).chart z from
        coverBaseExtension_apply S.bundle (S.atlas.charts s) q z] at hh
    rw [actualFixedChartModelTest_normal S s q F psi z hzbase hpsiz]
    exact hFread z hz.1
  let b := actualCompactOffAxisOriginalCore S hS a ha C hCc hzero S.order
  refine ⟨b,hCc,hzero,?_⟩
  intro z hz
  exact ⟨hread z hz,
    actualNormalPhysicalTest_covariant S hS s U hU hUoff a ha T hread z hz⟩

#print axioms exists_actualNormalOriginalCoreTests
end KnotHolonomy.ContractRevision20261030.ActualNormalOriginalCoreTests
end
