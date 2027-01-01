import KnotHolonomy.ContractRevision20261029.ActualFixedChartModelTests
import KnotHolonomy.ContractRevision20261029.ActualCompactEndChartTests

/-! Every compact smooth normal test on a constructed off-axis patch of
the original physical end is realized by an actual smooth compact tensor
in the same bundle. The compact carrier is the literal physical image of
the normal test support. These are test objects, not regularity assumptions
on the original maximal-domain field. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalEndTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeOrbifoldBaseDifferential
open NativeCoverCoordinateDifferential NativeCanonicalNormalTensor NativeContinuousTensorNormalLift
open KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly
open ActualSupportedEndSuspension ActualCompactEndChartTests ActualFixedChartModelTests
open ActualNormalCoordinateLocalInverse ActualNormalTestPushforward

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- The test patch is chosen before the degree and normal test. Every
resulting tensor is actually smooth, compact in the same physical end,
and reads back as the exact prescribed normal test on that patch. -/
theorem exists_actualNormalPhysicalEndTests (s : Completion.Surface d) (side : Bool)
    (z₀ : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hz₀tail : coverPoint nu (S.atlas.charts s).chart z₀ ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ z₀.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      ∀ (p : ℕ) (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∃ a : CovariantTensor S.bundle p,
          SmoothTensor AdjointModel a ∧
          ∃ L : Set (ASDGeometry.Complement S.completion), IsCompact L ∧
            L ⊆ actualPhysicalTailSet S side ∧
            (∀ x, x ∉ L → a x = 0) ∧
            L = (coverBaseExtension S.bundle (S.atlas.charts s)
              (coverPoint nu (S.atlas.charts s).chart z₀)) '' tsupport T ∧
            ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
              z.val ∈ U → nativeNormalTensorPullback S s a z.val = T z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let q := coverPoint nu (S.atlas.charts s).chart z₀
  obtain ⟨e,he,hz₀,hes,hetest⟩ := exists_actualNormalSmoothTestModel S hS s z₀
  let O := nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q ∩
    actualPhysicalTailSet S side
  have hO : IsOpen O :=
    (nativeTensorChartBase_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q).inter
      (actualPhysicalTailSet_isOpen S side)
  have hqO : q ∈ O := ⟨nativeTensorChartBase_self (n := 4) AdjointModel (V := Fiber S.bundle) q,hz₀tail⟩
  obtain ⟨psi,_,hpsiO⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
    (hO.mem_nhds hqO)
  obtain ⟨V,hVone,hV,hqV⟩ := mem_nhds_iff.mp psi.eventuallyEq_one
  let b := coverBaseExtension S.bundle (S.atlas.charts s) q
  have hb : ContinuousOn b e.source := by
    intro z hz
    exact (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q
      ⟨z,(hes hz).1⟩).continuousAt.continuousWithinAt
  let U := e.source ∩ b ⁻¹' V
  have hU : IsOpen U := hb.isOpen_inter_preimage e.open_source hV
  have hzU : z₀.val ∈ U := by
    refine ⟨hz₀,?_⟩
    change b z₀.val ∈ V
    rw [show b z₀.val = q from coverBaseExtension_apply S.bundle (S.atlas.charts s) q z₀]
    exact hqV
  have hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    fun z hz => (hes hz.1).1
  have hbone (z : Model 4) (hz : z ∈ U) : psi (b z) = 1 := hVone hz.2
  refine ⟨U,hU,hzU,hUoff,?_⟩
  intro p T hT hTc hTs
  obtain ⟨F,hF,hFc,hFtarget,hFsupport,hFread⟩ :=
    hetest p T hT hTc (fun z hz => (hTs hz).1)
  let a := actualFixedChartModelTest S q F psi
  have hpsibase : tsupport (fun x => psi x) ⊆
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q :=
    fun x hx => (hpsiO hx).1
  have ha : SmoothTensor AdjointModel a :=
    actualFixedChartModelTest_smooth S q F hF psi psi.contMDiff hpsibase
  let L := b '' tsupport T
  have hLc : IsCompact L := hTc.isCompact.image_of_continuousOn
    (hb.mono (fun z hz => (hTs hz).1))
  have hLtail : L ⊆ actualPhysicalTailSet S side := by
    rintro x ⟨z,hz,rfl⟩
    apply (hpsiO ?_).2
    apply subset_tsupport (fun x => psi x)
    change psi (b z) ≠ 0
    rw [hbone z (hTs hz)]
    exact one_ne_zero
  have hzero (x : ASDGeometry.Complement S.completion) (hx : x ∉ L) : a x = 0 := by
    by_cases hxs : x ∈ tsupport (fun x => psi x)
    · have hxbase := hpsibase hxs
      have hFzero : F (extChartAt (𝓡 4) q x) = 0 := by
        by_contra hFnz
        obtain ⟨z,hz,hzeq⟩ := hFsupport (subset_tsupport F hFnz)
        have hzbase := (hes (hTs hz).1).2
        have hbx : b z = x := by
          apply (extChartAt (𝓡 4) q).injOn hzbase.1 hxbase.1
          change coverCoordinates S.bundle (S.atlas.charts s) q z = _
          rw [← he]
          exact hzeq
        exact hx ⟨z,hz,hbx⟩
      apply ContinuousMultilinearMap.ext
      intro v
      change psi x • (trivializationAt AdjointModel (Fiber S.bundle) q).symmL ℝ x
        (nativeScalarChartModel AdjointModel ASDDomains.coefficientBasis
          (actualModelTestCoefficients F) (extChartAt (𝓡 4) q x)
          (fun j => (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).continuousLinearMapAt ℝ x (v j))) = 0
      rw [actualModelTestCoefficients_reconstruct,hFzero]
      simp
    · exact actualFixedChartModelTest_zero S q x F psi hxs
  refine ⟨a,ha,L,hLc,hLtail,hzero,rfl,?_⟩
  intro z hz
  have hzbase : coverPoint nu (S.atlas.charts s).chart z ∈
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q := by
    have hh := (hes hz.1).2
    rwa [mem_preimage,coverBaseExtension_apply S.bundle (S.atlas.charts s) q z] at hh
  have hpsiz : psi (coverPoint nu (S.atlas.charts s).chart z) = 1 := by
    have hh := hbone z.val hz
    rwa [show b z.val = coverPoint nu (S.atlas.charts s).chart z from
      coverBaseExtension_apply S.bundle (S.atlas.charts s) q z] at hh
  rw [actualFixedChartModelTest_normal S s q F psi z hzbase hpsiz]
  exact hFread z hz.1

#print axioms exists_actualNormalPhysicalEndTests
end KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalEndTests
end
