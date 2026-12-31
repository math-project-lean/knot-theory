import KnotHolonomy.ProofExecution20261113.OriginalTheSameWeightedGraphReadsItsTwoProjectedRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDRegularSourcePRO002RealizationConnectionRows
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal Matrix
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 24000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 450000
set_option linter.style.haveILetI false
open OriginalTheSameWeightedGraphReadsItsTwoProjectedRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWeightedPairControlsTheActualProjectedRows

universe u

private theorem projected_pair
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let φ := S.weight
    let X := originalNativeSobolevSubmodule S
    let Y := ASDLinearization.TargetSpace μ 4
    let read := fun (a : Y) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp a).1 0 q,(WithLp.ofLp a).2 0 q)
    let R := fun q => nativeFirstRows (preferredOrientationSign G q)
    ∀ (W : Submodule ℝ Y) (T : X 1 4 →L[ℝ] W)
      (B : P → NativeCoordinate 1 →L[ℝ] NativePointRows) (ι : X 1 4 →L[ℝ] X 1 3),
    (∀ x : X 1 4, ∀ᵐ q ∂μ,
      R q ((ι x).val 1 q) + B q ((ι x).val 0 q) = φ q • read (T x).val q) →
    ∀ (C : ℝ),
    (∀ (v w : X 1 3) (z : X 1 1), z.val 0 = w.val 0 →
      (∀ᵐ q ∂μ, (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).1 =
        (WithLp.ofLp (R q (v.val 1 q) + B q (v.val 0 q))).1 ∧
        (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).2 = 0) →
      ‖w‖ ≤ C * (‖v‖ + ‖w.val 0‖)) →
    ∀ x y : X 1 4, (T y).val = WithLp.toLp 2 ((WithLp.ofLp (T x).val).1,0) →
      ‖ι y‖ ≤ C * (‖ι x‖ + ‖(ι y).val 0‖) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro μ φ X Y read R W T B ι h C hC x y hy
  let z : X 1 1 := ⟨actualOriginalJetRestriction S 1 1 3 (by decide) (ι y).val,
    actual_original_jet_restriction_maps_sobolev_set S 1 1 3 (by decide)
      (ι y).val (ι y).property⟩
  have e0 : z.val 0 = (ι y).val 0 := by
    change actualOriginalJetRestriction S 1 1 3 (by decide) (ι y).val 0 = _
    rewrite [actual_original_jet_restriction_value]
    rfl
  have e1 : z.val 1 = (ι y).val 1 := by
    change actualOriginalJetRestriction S 1 1 3 (by decide) (ι y).val 1 = _
    rewrite [actual_original_jet_restriction_value]
    rfl
  apply hC (ι x) (ι y) z e0
  have zero : ∀ᵐ q ∂μ, (0 : Lp (NativeCoordinate 2) 2 μ) q = 0 :=
    Lp.coeFn_zero _ _ _
  filter_upwards [h x,h y,zero] with q hxq hyq hq
  rw [e0,e1,hxq,hyq,hy]
  constructor
  · rfl
  · change φ q • ((0 : Lp (NativeCoordinate 2) 2 μ) q) = 0
    rw [hq,smul_zero]

theorem weighted_projected_pair :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    let φ := S.weight
    let X := originalNativeSobolevSubmodule S
    let Y := fun k : ℕ => ASDLinearization.TargetSpace μ k
    let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k
    let jet := fun k => ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
    let s := preferredOrientationSign G
    let R := fun q => nativeFirstRows (s q)
    let L := fun q => actualOriginalCutoffRows (s q) (fun i => d q (CovariantSobolev.metricFrame g q i))
    let read := fun (k : ℕ) (a : Y k) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp a).1 0 q,(WithLp.ofLp a).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (β : ASDAdjoint.CovariantTensor E 1) (TY : Submodule ℝ (Y 1)) (W : Submodule ℝ (Y 4))
      (Pa : X 1 1 →L[ℝ] TY) (T : X 1 4 →L[ℝ] W)
      (B : P → NativeCoordinate 1 →L[ℝ] NativePointRows) (ι : X 1 4 →L[ℝ] X 1 3),
      ASDLinearization.Realizes E J S.atlas g μ A D 1 φ β (X 1 1) TY Pa →
      ASDLinearization.Realizes E J S.atlas g μ A D 4 φ β (X 1 4) W T →
      (∀ z : X 1 1, read 1 (Pa z).val =ᵐ[μ]
        fun q => R q (z.val 1 q) + L q (z.val 0 q) + B q (z.val 0 q)) →
      (∀ (a : Core 4) (x : X 1 4), x.val = jet 4 a →
        ∃ b : Core 3, (ι x).val = jet 3 b ∧ b.val.val = fun q => φ q • a.val.val q) →
      (∀ x : X 1 4, ∀ᵐ q ∂μ, (ι x).val 0 q = φ q • x.val 0 q) →
    ∀ (C : ℝ),
    (∀ (v w : X 1 3) (z : X 1 1), z.val 0 = w.val 0 →
      (∀ᵐ q ∂μ, (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).1 =
        (WithLp.ofLp (R q (v.val 1 q) + B q (v.val 0 q))).1 ∧
        (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).2 = 0) →
      ‖w‖ ≤ C * (‖v‖ + ‖w.val 0‖)) →
    ∀ x y : X 1 4, (T y).val = WithLp.toLp 2 ((WithLp.ofLp (T x).val).1,0) →
      ‖ι y‖ ≤ C * (‖ι x‖ + ‖(ι y).val 0‖) := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g μ A D φ X Y Core jet d s R L read hφ hp β TY W Pa T B ι hPa hT ha hCore hι
  have hHigh := weighted_high_read S hGeom hφ hp β TY W Pa T B ι hPa hT ha hCore hι
  exact projected_pair S W T B ι hHigh

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    let φ := S.weight
    let X := originalNativeSobolevSubmodule S
    let Y := fun k : ℕ => ASDLinearization.TargetSpace μ k
    let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val D 1 k
    let jet := fun k => ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 k
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
    let s := preferredOrientationSign G
    let R := fun q => nativeFirstRows (s q)
    let L := fun q => actualOriginalCutoffRows (s q) (fun i => d q (CovariantSobolev.metricFrame g q i))
    let read := fun (k : ℕ) (a : Y k) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp a).1 0 q,(WithLp.ofLp a).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (β : ASDAdjoint.CovariantTensor E 1) (TY : Submodule ℝ (Y 1)) (W : Submodule ℝ (Y 4))
      (Pa : X 1 1 →L[ℝ] TY) (T : X 1 4 →L[ℝ] W)
      (B : P → NativeCoordinate 1 →L[ℝ] NativePointRows) (ι : X 1 4 →L[ℝ] X 1 3),
      ASDLinearization.Realizes E J S.atlas g μ A D 1 φ β (X 1 1) TY Pa →
      ASDLinearization.Realizes E J S.atlas g μ A D 4 φ β (X 1 4) W T →
      (∀ z : X 1 1, read 1 (Pa z).val =ᵐ[μ]
        fun q => R q (z.val 1 q) + L q (z.val 0 q) + B q (z.val 0 q)) →
      (∀ (a : Core 4) (x : X 1 4), x.val = jet 4 a →
        ∃ b : Core 3, (ι x).val = jet 3 b ∧ b.val.val = fun q => φ q • a.val.val q) →
      (∀ x : X 1 4, ∀ᵐ q ∂μ, (ι x).val 0 q = φ q • x.val 0 q) →
    ∀ (C : ℝ),
    (∀ (v w : X 1 3) (z : X 1 1), z.val 0 = w.val 0 →
      (∀ᵐ q ∂μ, (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).1 =
        (WithLp.ofLp (R q (v.val 1 q) + B q (v.val 0 q))).1 ∧
        (WithLp.ofLp (R q (z.val 1 q) + B q (z.val 0 q))).2 = 0) →
      ‖w‖ ≤ C * (‖v‖ + ‖w.val 0‖)) →
    ∀ x y : X 1 4, (T y).val = WithLp.toLp 2 ((WithLp.ofLp (T x).val).1,0) →
      ‖ι y‖ ≤ C * (‖ι x‖ + ‖(ι y).val 0‖) := weighted_projected_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheWeightedPairControlsTheActualProjectedRows
