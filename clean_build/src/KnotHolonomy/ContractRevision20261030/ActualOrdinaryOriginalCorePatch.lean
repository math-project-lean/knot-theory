import KnotHolonomy.ContractRevision20261030.ActualCompactOffAxisCore
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalEndTests
import KnotHolonomy.ContractRevision20261021.ASDLinearization

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the compact one-form tests needed by the original reference-output
annihilator. A patch at the requested ordinary chart point is chosen
before the test. Every compact smooth model there is the SAME physical
value of an original order-m InputCore element. No end-tail condition or
unrestricted density of H1 sections is introduced.

The compact physical support is explicitly the inverse-chart image of
the model support. CompactOffAxisCore supplies the original full normal
extension/deck condition and finite original jets; it does not replace
the prescribed orbifold core.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryOriginalCorePatch
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly
open KnotHolonomy.ContractRevision20261029.ActualFixedChartModelTests
open KnotHolonomy.ContractRevision20261030.ActualCompactOffAxisCore

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

include hS in
/-- The patch and original core precede every compact model test. -/
theorem exists_actualOrdinaryOriginalCorePatch
    (q : ASDGeometry.Complement S.completion) (zstar : Model 4)
    (hzstar : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      zstar ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ zstar ∈ U ∧
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∃ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order,
          IsCompact ((extChartAt (𝓡 4) q).symm '' tsupport T) ∧
          (∀ x ∉ (extChartAt (𝓡 4) q).symm '' tsupport T, b.val.val x = 0) ∧
          ∀ z ∈ U, nativeFixedChartModelTensor AdjointModel q b.val.val
            ((extChartAt (𝓡 4) q).symm z) = T z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let O := nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q
  have hO : IsOpen O := nativeTensorChartBase_isOpen (n := 4) AdjointModel q
  let xstar := (extChartAt (𝓡 4) q).symm zstar
  have hxO : xstar ∈ O := nativeTensorChartBase_inverse_mem AdjointModel q zstar hzstar
  obtain ⟨psi,_,hpsiO⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) xstar).mem_iff.mp
    (hO.mem_nhds hxO)
  obtain ⟨V,hVone,hV,hqV⟩ := mem_nhds_iff.mp psi.eventuallyEq_one
  let U := chartDomain AdjointModel (V := Fiber S.bundle) q ∩
    (extChartAt (𝓡 4) q).symm ⁻¹' V
  have hb : ContinuousOn ((extChartAt (𝓡 4) q).symm)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) q).mono (fun _ hz => hz.1)
  have hU : IsOpen U := hb.isOpen_inter_preimage
    (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q) hV
  have hqU : zstar ∈ U := ⟨hzstar,hqV⟩
  have hbone (z : Model 4) (hz : z ∈ U) :
      psi ((extChartAt (𝓡 4) q).symm z) = 1 := hVone hz.2
  refine ⟨U,hU,hqU,(fun _ hz => hz.1),?_⟩
  intro T hT hTc hTs
  let a := actualFixedChartModelTest S q T psi
  have ha : SmoothTensor AdjointModel a :=
    actualFixedChartModelTest_smooth S q T hT psi psi.contMDiff hpsiO
  let C := (extChartAt (𝓡 4) q).symm '' tsupport T
  have hCc : IsCompact C := hTc.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓡 4) q).mono (fun _ hz => (hTs hz).1.1))
  have hzero (x : ASDGeometry.Complement S.completion) (hx : x ∉ C) : a x = 0 := by
    by_cases hxs : x ∈ tsupport (fun x => psi x)
    · have hxbase := hpsiO hxs
      have hTzero : T (extChartAt (𝓡 4) q x) = 0 := by
        by_contra hTnz
        exact hx ⟨extChartAt (𝓡 4) q x,subset_tsupport T hTnz,
          (extChartAt (𝓡 4) q).left_inv hxbase.1⟩
      apply ContinuousMultilinearMap.ext
      intro v
      change psi x • (trivializationAt AdjointModel (Fiber S.bundle) q).symmL ℝ x
        (nativeScalarChartModel AdjointModel ASDDomains.coefficientBasis
          (actualModelTestCoefficients T) (extChartAt (𝓡 4) q x)
          (fun j => (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).continuousLinearMapAt ℝ x (v j))) = 0
      rw [actualModelTestCoefficients_reconstruct,hTzero]
      simp
    · exact actualFixedChartModelTest_zero S q x T psi hxs
  let b := actualCompactOffAxisOriginalCore S hS a ha C hCc hzero S.order
  refine ⟨b,hCc,hzero,?_⟩
  intro z hz
  change nativeFixedChartModelTensor AdjointModel q a
    ((extChartAt (𝓡 4) q).symm z) = T z
  rw [actualFixedChartModelTest_model S q _ T psi
    (nativeTensorChartBase_inverse_mem AdjointModel q z hz.1),hbone z hz,
    (extChartAt (𝓡 4) q).right_inv hz.1.1]
  apply ContinuousMultilinearMap.ext
  intro v
  change (1 : ℝ) • T z v = T z v
  exact one_smul _ _

#print axioms exists_actualOrdinaryOriginalCorePatch
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryOriginalCorePatch
end
