import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicWeakIntegral

/-! One actual common sheet is selected from geometry before every test
and every rough maximal pair. It has literal normal-map injectivity,
the actual parallel-time germ, and physical realization of every compact
normal tensor test with its SAME covariant first derivative. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualIntrinsicNormalTestPatch
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeOrbifoldBaseDifferential
open NativeNormalCoverCovariantTensor NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualSupportedEndSuspension ActualPhysicalIntrinsicWeakIdentity
open ActualNormalPhysicalTestJets ActualNormalTestPushforward ActualNormalSheetIntegral

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

theorem exists_actualIntrinsicNormalTestPatch
    (s : Completion.Surface disk) (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let q0 := coverPoint nu (S.atlas.charts s).chart z
    let b := coverBaseExtension S.bundle (S.atlas.charts s) q0
    ∃ Z : ASDConfiguration.VectorField (G := S.completion),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Z q⟩ : TangentBundle (𝓡 4) _)) ∧
    ∃ U : Set (Model 4), IsOpen U ∧ z.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      InjOn (ASDGeometry.normalUniformizingCoordinates nu) U ∧
      (∀ y ∈ U, b y ∈ actualPhysicalTailSet S side) ∧
      (∀ y ∈ U, Z =ᶠ[𝓝 (b y)] actualParallelEndFrame S.completion nu z0 side anchor 0) ∧
      ∀ (p : ℕ) (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∃ (a : CovariantTensor S.bundle p) (ha : SmoothTensor AdjointModel a),
          ∃ C : Set (ASDGeometry.Complement S.completion), IsCompact C ∧
            C ⊆ actualPhysicalTailSet S side ∧ (∀ q ∉ C, a q = 0) ∧
            C = b '' tsupport T ∧
            ∀ y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
              y.val ∈ U → nativeNormalTensorPullback S s a y.val = T y.val ∧
                nativeNormalTensorPullback S s
                  (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val a ha) y.val =
                    actualReferenceCoverCovariantTensor S hS s T y.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q0 := coverPoint nu (S.atlas.charts s).chart z
  let b := coverBaseExtension S.bundle (S.atlas.charts s) q0
  obtain ⟨Z,hZ,V,hV,hqV,hVtail,hZV⟩ := exists_actualIntrinsicTargetTestPatch S z0 side anchor q0 hztail
  obtain ⟨U0,hU0,hzU0,hU0off,hreal⟩ := exists_actualNormalPhysicalEndTestJets S hS s side z hztail
  obtain ⟨e,he,hze,hes,hetest⟩ := exists_actualNormalSmoothTestModel S hS s z
  let U := (U0 ∩ e.source) ∩ b ⁻¹' V
  have hb : ContinuousOn b (U0 ∩ e.source) := by
    intro y hy
    exact (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q0
      ⟨y,hU0off hy.1⟩).continuousAt.continuousWithinAt
  have hU : IsOpen U := hb.isOpen_inter_preimage (hU0.inter e.open_source) hV
  have hzU : z.val ∈ U := by
    refine ⟨⟨hzU0,hze⟩,?_⟩
    change b z.val ∈ V
    rw [show b z.val = q0 from coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 z]
    exact hqV
  have hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    fun y hy => hU0off hy.1.1
  have hinj : InjOn (ASDGeometry.normalUniformizingCoordinates nu) U := by
    apply actualNormalUniformizing_injOn_of_coverCoordinates S hS s q0 U hUoff
    rw [← he]
    exact e.injOn.mono (fun y hy => hy.1.2)
  refine ⟨Z,hZ,U,hU,hzU,hUoff,hinj,(fun y hy => hVtail hy.2),
    (fun y hy => hZV _ hy.2),?_⟩
  intro p T hT hTc hTs
  obtain ⟨a,ha,C,hC,hCtail,hCs,hCimage,hread⟩ :=
    hreal p T hT hTc (fun y hy => (hTs hy).1.1)
  refine ⟨a,ha,C,hC,hCtail,hCs,hCimage,?_⟩
  intro y hy
  exact hread y hy.1.1

#print axioms exists_actualIntrinsicNormalTestPatch
end KnotHolonomy.ContractRevision20261029.ActualIntrinsicNormalTestPatch
end
