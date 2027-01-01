import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalEndTests
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowTestReadback

/-! One geometry-chosen ordinary patch supplies all actual compact
scalar/selfdual density-normalized row tests. The same physical time
germ and exact compact image support are retained for the original
maximal identity. Geometry precedes frozen frames, tests and rough pairs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualCompactOrdinaryRowTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeFixedChartTensorAssembly NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualPhysicalIntrinsicWeakIdentity ActualOrdinaryPhysicalEndTests
open ActualOrdinaryDualRowTests ActualOrdinaryRowTestModels ActualOrdinaryRowTestReadback
open ActualNormalRowTestModels ActualNormalRowTestReadback ActualPhysicalAlternatingTestProjection

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

theorem exists_actualCompactOrdinaryRowTests (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ Z : ASDConfiguration.VectorField (G := S.completion),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) _)) ∧
    ∃ V : Set (ASDGeometry.Complement S.completion), IsOpen V ∧ q ∈ V ∧
      V ⊆ actualPhysicalTailSet S side ∧
      (∀ x ∈ V, Z =ᶠ[𝓝 x] actualParallelEndFrame S.completion nu circle0 side anchor 0) ∧
    ∃ U : Set (Model 4), IsOpen U ∧ extChartAt (𝓡 4) q q ∈ U ∧
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ y ∈ U, (extChartAt (𝓡 4) q).symm y ∈ V) ∧
      ∀ (z0 : Model 4) (r : Fin 4) (psi : Model 4 → AdjointModel),
        ContDiff ℝ ∞ psi → HasCompactSupport psi → tsupport psi ⊆ U →
        ∃ f : Section S.bundle, SmoothSection S.bundle S.adjoint f ∧
        ∃ F : ASDClosedGraph.TwoForm S.bundle,
          SmoothTensor AdjointModel (fun x => (F x).toContinuousMultilinearMap) ∧
          (∀ x, ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x) = F x) ∧
        ∃ C : Set (ASDGeometry.Complement S.completion), IsCompact C ∧ C ⊆ V ∧
          (∀ x ∉ C, f x = 0) ∧ (∀ x ∉ C, F x = 0) ∧
          C = (extChartAt (𝓡 4) q).symm '' tsupport psi ∧
          ∀ y (hyq : y ∈ chartDomain AdjointModel (V := Fiber S.bundle) q), y ∈ U →
            f ((extChartAt (𝓡 4) q).symm y) =
              actualOrdinaryRowScalarTest S q y hyq r (actualOrdinaryDensityNormalizedTest S q psi y) ∧
            F ((extChartAt (𝓡 4) q).symm y) =
              actualOrdinaryRowTwoTest S q z0 y hyq r (actualOrdinaryDensityNormalizedTest S q psi y) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨Z,hZ,V,hV,hqV,hVtail,hZV⟩ := exists_actualIntrinsicTargetTestPatch S circle0 side anchor q hqtail
  obtain ⟨U0,hU0,hqU0,hU0Q,hU0tail,hreal⟩ := exists_actualOrdinaryPhysicalEndTests S side q hqtail
  let U := U0 ∩ (extChartAt (𝓡 4) q).symm ⁻¹' V
  have hb : ContinuousOn ((extChartAt (𝓡 4) q).symm) U0 :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) q).mono (fun _ hy => (hU0Q hy).1)
  have hU : IsOpen U := hb.isOpen_inter_preimage hU0 hV
  have hqU : extChartAt (𝓡 4) q q ∈ U := by
    refine ⟨hqU0,?_⟩
    change (extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q q) ∈ V
    rwa [(extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)]
  have hUQ : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q := fun _ hy => hU0Q hy.1
  refine ⟨Z,hZ,V,hV,hqV,hVtail,hZV,U,hU,hqU,hUQ,(fun _ hy => hy.2),?_⟩
  intro z0 r psi hpsi hc hs
  have hsTarget : tsupport psi ⊆ (extChartAt (𝓡 4) q).target := fun _ hy => (hUQ (hs hy)).1
  let phi := actualOrdinaryDensityNormalizedTest S q psi
  have hphi : ContDiff ℝ ∞ phi := actualOrdinaryDensityNormalizedTest_contDiff S q psi hpsi hsTarget
  have hphiS : Function.support phi ⊆ Function.support psi := actualOrdinaryDensityNormalizedTest_support S q psi
  let T0 := actualNormalRowScalarModel r phi
  let T2 := actualOrdinaryRowRawTwoModel S q z0 r phi
  have hT0 : ContDiff ℝ ∞ T0 := actualNormalRowScalarModel_contDiff r phi hphi
  have hT2 : ContDiff ℝ ∞ T2 := actualOrdinaryRowRawTwoModel_contDiff S q z0 r phi hphi
    ((closure_mono hphiS).trans hsTarget)
  have hsp0 : Function.support T0 ⊆ Function.support psi := (actualNormalRowScalarModel_support r phi).trans hphiS
  have hsp2 : Function.support T2 ⊆ Function.support psi := (actualOrdinaryRowRawTwoModel_support S q z0 r phi).trans hphiS
  have hts0 : tsupport T0 ⊆ tsupport psi := closure_mono hsp0
  have hts2 : tsupport T2 ⊆ tsupport psi := closure_mono hsp2
  obtain ⟨a0,ha0,C0,hC0,hC0tail,ha0C,hC0image,hread0⟩ :=
    hreal 0 T0 hT0 (hc.mono hsp0) (fun y hy => (hs (hts0 hy)).1)
  obtain ⟨a2,ha2,C2,hC2,hC2tail,ha2C,hC2image,hread2⟩ :=
    hreal 2 T2 hT2 (hc.mono hsp2) (fun y hy => (hs (hts2 hy)).1)
  let f := actualTensorZeroSection S.bundle a0
  let F := actualPhysicalSelfDualTest S.bundle S.metricData.metric a2
  let C := (extChartAt (𝓡 4) q).symm '' tsupport psi
  have hC0sub : C0 ⊆ C := by rw [hC0image]; exact image_mono hts0
  have hC2sub : C2 ⊆ C := by rw [hC2image]; exact image_mono hts2
  have hC : IsCompact C := hc.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓡 4) q).mono hsTarget)
  have hCV : C ⊆ V := by
    rintro x ⟨y,hy,rfl⟩
    exact (hs hy).2
  have hfC : ∀ x ∉ C, f x = 0 := by
    intro x hx
    exact actualTensorZeroSection_support S.bundle a0 C0 ha0C x (fun hh => hx (hC0sub hh))
  have hFC : ∀ x ∉ C, F x = 0 := by
    intro x hx
    exact actualPhysicalSelfDualTest_support S.bundle S.metricData.metric a2 C2 ha2C x (fun hh => hx (hC2sub hh))
  refine ⟨f,actualTensorZeroSection_smooth S.bundle S.adjoint a0 ha0,F,
    actualPhysicalSelfDualTest_smooth S.bundle S.adjoint S.metricData.metric a2 ha2,
    actualPhysicalSelfDualTest_isSelfDual S.bundle S.metricData.metric a2,
    C,hC,hCV,hfC,hFC,rfl,?_⟩
  intro y hyq hy
  exact ⟨actualTensorZeroSection_ordinaryRow_readback S q y hyq r phi a0 (hread0 y hy.1),
    actualPhysicalSelfDualTest_ordinaryRow_readback S q z0 y hyq r phi a2 (hread2 y hy.1)⟩

#print axioms exists_actualCompactOrdinaryRowTests
end KnotHolonomy.ContractRevision20261029.ActualCompactOrdinaryRowTests
end
