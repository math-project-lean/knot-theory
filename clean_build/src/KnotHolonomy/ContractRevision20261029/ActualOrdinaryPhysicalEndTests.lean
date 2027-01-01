import KnotHolonomy.ContractRevision20261029.ActualFixedChartModelTests
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCompactIntegral
import KnotHolonomy.ContractRevision20261029.ActualCompactEndChartTests

/-! Every compact smooth ordinary model on a geometry-chosen end patch
is realized in the original physical tensor bundle. Its actual compact
carrier is the image of the prescribed support. The patch precedes all
degrees, test models, rough maximal pairs and time cutoffs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalEndTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.FixedChartSmoothAssembly
open KnotHolonomy.ContractRevision20261029
open ActualFixedChartModelTests ActualSupportedEndSuspension ActualCompactEndChartTests

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

theorem exists_actualOrdinaryPhysicalEndTests (side : Bool)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ extChartAt (𝓡 4) q q ∈ U ∧
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (p : ℕ) (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∃ a : CovariantTensor S.bundle p, SmoothTensor AdjointModel a ∧
          ∃ C : Set (ASDGeometry.Complement S.completion), IsCompact C ∧
            C ⊆ actualPhysicalTailSet S side ∧ (∀ x ∉ C, a x = 0) ∧
            C = (extChartAt (𝓡 4) q).symm '' tsupport T ∧
            ∀ z ∈ U, nativeFixedChartModelTensor AdjointModel q a
              ((extChartAt (𝓡 4) q).symm z) = T z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let O := nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q ∩
    actualPhysicalTailSet S side
  have hO : IsOpen O := (nativeTensorChartBase_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q).inter
    (actualPhysicalTailSet_isOpen S side)
  have hqO : q ∈ O := ⟨nativeTensorChartBase_self (n := 4) AdjointModel (V := Fiber S.bundle) q,hqtail⟩
  obtain ⟨psi,_,hpsiO⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
    (hO.mem_nhds hqO)
  obtain ⟨V,hVone,hV,hqV⟩ := mem_nhds_iff.mp psi.eventuallyEq_one
  let U := chartDomain AdjointModel (V := Fiber S.bundle) q ∩ (extChartAt (𝓡 4) q).symm ⁻¹' V
  have hb : ContinuousOn ((extChartAt (𝓡 4) q).symm)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) q).mono (fun _ hz => hz.1)
  have hU : IsOpen U := hb.isOpen_inter_preimage
    (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q) hV
  have hqU : extChartAt (𝓡 4) q q ∈ U := by
    refine ⟨nativeTensorChartBase_chart_mem AdjointModel q q
      (nativeTensorChartBase_self (n := 4) AdjointModel (V := Fiber S.bundle) q),?_⟩
    change (extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q q) ∈ V
    rwa [(extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)]
  have hbone (z : Model 4) (hz : z ∈ U) : psi ((extChartAt (𝓡 4) q).symm z) = 1 := hVone hz.2
  have hUtail (z : Model 4) (hz : z ∈ U) :
      (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side := by
    apply (hpsiO ?_).2
    apply subset_tsupport (fun x => psi x)
    change psi ((extChartAt (𝓡 4) q).symm z) ≠ 0
    rw [hbone z hz]
    exact one_ne_zero
  refine ⟨U,hU,hqU,(fun _ hz => hz.1),hUtail,?_⟩
  intro p T hT hTc hTs
  let a := actualFixedChartModelTest S q T psi
  have hpsibase : tsupport (fun x => psi x) ⊆
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q := fun _ hx => (hpsiO hx).1
  have ha : SmoothTensor AdjointModel a :=
    actualFixedChartModelTest_smooth S q T hT psi psi.contMDiff hpsibase
  let C := (extChartAt (𝓡 4) q).symm '' tsupport T
  have hCc : IsCompact C := hTc.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓡 4) q).mono (fun _ hz => (hTs hz).1.1))
  have hCtail : C ⊆ actualPhysicalTailSet S side := by
    rintro x ⟨z,hz,rfl⟩
    exact hUtail z (hTs hz)
  have hzero (x : ASDGeometry.Complement S.completion) (hx : x ∉ C) : a x = 0 := by
    by_cases hxs : x ∈ tsupport (fun x => psi x)
    · have hxbase := hpsibase hxs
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
  refine ⟨a,ha,C,hCc,hCtail,hzero,rfl,?_⟩
  intro z hz
  rw [actualFixedChartModelTest_model S q _ T psi
    (nativeTensorChartBase_inverse_mem AdjointModel q z hz.1),hbone z hz,
    (extChartAt (𝓡 4) q).right_inv hz.1.1]
  apply ContinuousMultilinearMap.ext
  intro v
  change (1 : ℝ) • T z v = T z v
  exact one_smul _ _

#print axioms exists_actualOrdinaryPhysicalEndTests
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalEndTests
end
