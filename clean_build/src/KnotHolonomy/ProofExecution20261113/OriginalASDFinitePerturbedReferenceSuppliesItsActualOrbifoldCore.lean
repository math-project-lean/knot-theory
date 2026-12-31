import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteEndLiftVanishesNearItsActualSurface
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceLiftIsSmoothOnItsActualComplement
import KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePerturbedReferenceSuppliesItsActualCoreGraphValue

noncomputable section

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalASDFiniteEndLiftVanishesNearItsActualSurface
open KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceLiftIsSmoothOnItsActualComplement
open KnotHolonomy.ProofExecution20261113.OriginalASDSamePerturbedReferenceSuppliesItsActualCoreGraphValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 650000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceSuppliesItsActualOrbifoldCore

universe u

open private actual_adjoint_cover_chart axisCoordEquiv originalAxisTensorLift
  originalAxisTensorLift_value from KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness
open private actual_off_axis_source_iff from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

/-- The local uniformizing read consumed by B1772 for this very two-form. -/
def LocalChartRead {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (W0 : ASDClosedGraph.TwoForm S.bundle)
    (s : Completion.Surface d) (z : Model 4) : Prop :=
  let G := S.completion
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  ∃ (O : Set (Model 4))
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4)
      ASDAdjoint.AdjointModel),
    IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧ ContDiffOn ℝ ∞ f O ∧
    ∀ (y : ASDAdjoint.OffAxisSource ν C.chart), y.val ∈ O →
      ∀ v : Fin 2 → Model 4,
        f y.val v = C.fiberIsometry y
          (W0 (ASDAdjoint.coverPoint ν C.chart y)
            (fun i => ASDAdjoint.coverTangent ν C.chart y (v i)))

def LocalReferenceRead {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (P : Data K)
    (V : ∀ side, SmoothGradientOutput ν (P.family side)) : Prop :=
  ∀ (R0 : EndRestrictionOutput S S.reference.val.val) (W0 : ASDClosedGraph.TwoForm S.bundle),
    (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
      R0.connection side r hr = S.boundary side) →
    LiftRepresents S P V S.reference.val.val R0 W0 →
    ∀ s : Completion.Surface d,
      ∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart,
        LocalChartRead S W0 s z

def ExpectedWholeB2544 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (P.family side)),
    ∀ (n : Bool → ℕ), (ν : ℝ) ≠ 0 →
    (∀ (side : Bool) (i : ℕ), n side ≤ i → P.fixed side i = 0) →
    (∀ (side : Bool) (i : ℕ), n side ≤ i → P.transition side i = 0) →
    S.GeometryConditions → P.CutoffConditions →
    LocalReferenceRead S P V ∧
    ((∀ side : Bool,
      let Kb := ASDGeometry.endKnot (K := K) side
      ∃ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0)
        (A : FloerPerturbations.SmoothConnection Kb)
        (B : FloerGeometricContracts.BoundaryRealizationData Kb ν ell hn A k)
        (Gd : FloerCriticalContracts.BoundaryGradientOutput Kb ν ell hn A k B)
        (T : FloerCriticalContracts.TotalGradientOutput Kb ν ell hn A k B)
        (N : FloerCriticalContracts.NativePerturbationRealizationOutput Kb ν ell hn A k B Gd)
        (_normalization : FloerCriticalContracts.NativeFlowNormalizationOutput Kb ν ell hn A k B Gd T)
        (hFamily : B.family = P.family side)
        (c : FloerGeometricContracts.Core Kb ν ell hn A k),
        FloerGeometricContracts.coreConnection A c.val = S.boundary side ∧
        CobordismPerturbations.SmoothGradientBoundaryAgreement Kb ν ell hn A k B Gd N
          (hFamily.symm ▸ V side) ∧
        HasFDerivAt (𝕜 := ℝ)
          (FloerCriticalContracts.imoriFunctional Kb ν ell hn A k B (P.fixed side))
          0 (FloerGeometricContracts.coreToBanach Kb ν ell hn A k c)) →
    let G := S.completion
    let M := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let Aref := S.reference
    let g := S.metricData.metric
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let F := ASDAdjoint.AdjointModel
    let W := ASDAdjoint.Fiber E
    let Z := Model 4
    let Tan := TangentSpace (𝓡 4) (M := M)
    (∀ a : M,
      @Measurable M (F →L[ℝ] F) (borel M) (borel (F →L[ℝ] F))
        (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F W a).symmL ℝ q)) ∧
      @Measurable M (Z →L[ℝ] Z) (borel M) (borel (Z →L[ℝ] Z))
        (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z Tan q).symmL ℝ q))) →
      let a0 : CobordismPerturbations.ConnectionCore S :=
        letI : MeasurableSpace M := borel M
        ⟨CovariantSobolev.zeroCore (n := 4) F g S.nativeAdjoint.val ASDDomains.coefficientBasis
          S.measure (fun _ => 1) 1 (S.order - 1), by
          change ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 0
          intro s
          refine ⟨0, contDiffOn_const, ?_, ?_⟩
          · intro z v
            simp only [Pi.zero_apply, zero_apply, map_zero]
          · intro k z hz v
            simp only [Pi.zero_apply, zero_apply, map_zero]⟩
      let x0 : S.Configuration :=
        ASDDomains.ofCore E J S.atlas g S.measure Aref.val.val S.nativeAdjoint 1
          (S.order - 1) a0
      a0.val.val = 0 ∧ CobordismPerturbations.coreConnection S a0 = Aref.val.val ∧
      ∃ (R0 : CobordismPerturbations.EndRestrictionOutput S Aref.val.val)
        (W0 : ASDClosedGraph.TwoForm E) (F0 : ASDClosedGraph.TwoForm E)
        (b0 : CobordismPerturbations.EquationCore S),
        let y0 : CobordismPerturbations.EquationSpace S :=
          ASDDomains.ofCore E J S.atlas g S.measure Aref.val.val S.nativeAdjoint 2
            (S.order - 2) b0
        (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
          R0.connection side r hr = S.boundary side) ∧
        CobordismPerturbations.LiftRepresents S P V Aref.val.val R0 W0 ∧
        (∀ U : ASDClosedGraph.TwoForm E,
          CobordismPerturbations.LiftRepresents S P V Aref.val.val R0 U → U = W0) ∧
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2
          (fun q => (W0 q).toContinuousMultilinearMap) ∧
        ASDClosedGraph.CurvatureRepresents E Aref.val.val F0 ∧
        (∀ U : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E Aref.val.val U → U = F0) ∧
        (∀ q : M, b0.val.val q =
          (ASDClosedGraph.selfDualPart E g (F0 + W0) q).toContinuousMultilinearMap) ∧
        (∀ b : CobordismPerturbations.EquationCore S,
          (∀ q : M, b.val.val q =
            (ASDClosedGraph.selfDualPart E g (F0 + W0) q).toContinuousMultilinearMap) → b = b0) ∧
        (x0, y0) ∈
          CobordismPerturbations.CoreGraph S P V ∩ CobordismPerturbations.NonlinearGraph S P V ∧
        (y0.val = 0 → CobordismPerturbations.IsSolution S P V x0))

private theorem localChartRead_off_axis
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (W0 : ASDClosedGraph.TwoForm S.bundle) :
    let G := S.completion
    let _E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (fun q => (W0 q).toContinuousMultilinearMap) →
    ν ≠ 0 → ∀ (s : Completion.Surface d) (z : Model 4),
    z ∈ ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart → LocalChartRead S W0 s z := by
  classical
  intro G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hNative hν s z hz
  let C := S.atlas.charts s
  let z₀ : ASDAdjoint.OffAxisSource ν C.chart := ⟨z, hz⟩
  let q := ASDAdjoint.coverPoint ν C.chart z₀
  obtain ⟨e, hs, hCenter, hDom, he, _, _, _, hRecode⟩ := actual_adjoint_cover_chart S hν s z₀
  choose recode hRecodeSmooth hRecodeValue using hRecode 2
  let X := ASDAdjoint.AdjointModel
  let r := Module.finrank ℝ X
  let T : ASDAdjoint.CovariantTensor E 2 := fun p => (W0 p).toContinuousMultilinearMap
  let b := ASDDomains.coefficientBasis
  let readNative (x : Model 4) : EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r) :=
    WithLp.toLp 2 (fun γ => CovariantWeakSobolev.tensorCoefficient X b T q γ.1 γ.2 x)
  have hReadNative : ContDiffOn ℝ ∞ readNative
      (CovariantWeakSobolev.chartDomain (n := 4) X (V := ASDAdjoint.Fiber E) q) := by
    apply (contDiffOn_piLp 2).2
    intro γ
    let coordinate := (b.coord γ.2).toContinuousLinearMap
    exact coordinate.contDiff.comp_contDiffOn (hNative q γ.1)
  let read (word : Fin 2 → Fin 4) (x : Model 4) : X := recode word x (readNative (e x))
  have hRead (word : Fin 2 → Fin 4) : ContDiffOn ℝ ∞ (read word) e.source :=
    (hRecodeSmooth word).clm_apply (hReadNative.comp he (fun x hx => hDom (e.map_source hx)))
  let ob := stdOrthonormalBasis ℝ X
  let coordinates (x : Model 4) : EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r) :=
    WithLp.toLp 2 (fun γ => ⟪read γ.1 x, ob γ.2⟫_ℝ)
  have hCoordinates : ContDiffOn ℝ ∞ coordinates e.source := by
    apply (contDiffOn_piLp 2).2
    intro γ
    exact (hRead γ.1).inner ℝ contDiffOn_const
  let linear := axisCoordEquiv 2 ob
  letI : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) X) :=
    FiniteDimensional.of_injective linear.toLinearMap linear.injective
  let f (x : Model 4) := linear.symm (coordinates x)
  have hf : ContDiffOn ℝ ∞ f e.source :=
    linear.toContinuousLinearEquiv.symm.contDiff.comp_contDiffOn hCoordinates
  refine ⟨e.source, f, e.open_source, hCenter, fun x hx => (hs hx).1, hf, ?_⟩
  intro y hy v
  have hy' : (⟨y.val, hs hy⟩ : ASDAdjoint.OffAxisSource ν C.chart) = y := Subtype.ext rfl
  have hCoordinatesValue : coordinates y.val = linear (originalAxisTensorLift E C T y) := by
    apply PiLp.ext
    intro γ
    have hRow : read γ.1 y.val =
        originalAxisTensorLift E C T y (fun j => EuclideanSpace.single (γ.1 j) (1 : ℝ)) := by
      simpa only [originalAxisTensorLift_value, hy'] using hRecodeValue γ.1 T y.val hy
    change ⟪read γ.1 y.val, ob γ.2⟫_ℝ =
      TensorHSReadout.coord (EuclideanSpace.basisFun (Fin 4) ℝ) ob
        (originalAxisTensorLift E C T y) γ
    rw [hRow, TensorHSReadout.coord_apply]
    simp only [EuclideanSpace.basisFun_apply]
    rfl
  calc
    f y.val v = originalAxisTensorLift E C T y v := by
      change linear.symm (coordinates y.val) v = _
      rw [hCoordinatesValue, linear.symm_apply_apply]
    _ = _ := originalAxisTensorLift_value E C T y v

private theorem finiteReferenceLocalRead {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d ν omega) (P : Data K)
    (V : ∀ side, SmoothGradientOutput ν (P.family side)) (n : Bool → ℕ)
    (hν : (ν : ℝ) ≠ 0)
    (hFix : ∀ (side : Bool) (i : ℕ), n side ≤ i → P.fixed side i = 0)
    (hTrans : ∀ (side : Bool) (i : ℕ), n side ≤ i → P.transition side i = 0)
    (hGeom : S.GeometryConditions) (hCutoff : P.CutoffConditions) : LocalReferenceRead S P V := by
  intro R0 W0 hRef hLift s z hz
  by_cases hNormal : ASDGeometry.normalProjection z = 0
  · have hAxis := (actualFiniteEndLiftVanishesNearItsSurface S P V n hν hFix hTrans
      S.reference.val.val R0 W0 hLift).2.2.2.2.2.2.2
    obtain ⟨O, f, hRead, _⟩ := hAxis s z hz hNormal
    exact ⟨O, f, hRead⟩
  · have hOrdinary := the_original_perturbed_reference_lift_is_smooth_on_its_actual_complement
      S P V hGeom hCutoff R0 W0 hRef hLift
    have hνNat : ν ≠ 0 := fun h => hν (by simp [h])
    exact localChartRead_off_axis S W0 hOrdinary hνNat s z
      ((actual_off_axis_source_iff (ν := ν) (S.atlas.charts s).chart z).mpr ⟨hz, hNormal⟩)

theorem finiteReferenceSuppliesItsActualOrbifoldCore : ExpectedWholeB2544.{u} := by
  intro K d ν omega S P V n hν hFix hTrans hGeom hCutoff
  have hLocal := finiteReferenceLocalRead S P V n hν hFix hTrans hGeom hCutoff
  refine ⟨hLocal, ?_⟩
  intro hCritical G M E J Aref g
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro F W Z Tan hBorel
  exact the_same_original_perturbed_reference_supplies_its_actual_core_graph_value
    S P V hGeom hCutoff hCritical hBorel hLocal

end KnotHolonomy.ProofExecution20261113.OriginalASDFinitePerturbedReferenceSuppliesItsActualOrbifoldCore
