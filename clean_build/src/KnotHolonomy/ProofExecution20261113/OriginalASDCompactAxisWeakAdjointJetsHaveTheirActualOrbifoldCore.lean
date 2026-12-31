import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantAxisSlotsHaveOneSmoothDeckCore
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedAxisSlotsTransferTheirActualTestsAndAssembleInL2
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
import KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactAxisWeakAdjointJetsHaveTheirActualOrbifoldCore
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  0 < ν → S.GeometryConditions →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := M);
  let FiberMap := F →L[ℝ] F;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : M,
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  ∀ (s : Completion.Surface disk) (R r : ℝ),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let c := C.chart.chart.symm (Completion.surfaceMap disk s);
    let coord := fun z : Z => c + z;
    let Dc := coord ⁻¹' U;
    let Φ := ASDGeometry.uniformizingMap G ν C.chart;
    let K := fun t : ℝ => (Φ ∘ coord) '' Metric.closedBall (0 : Z) t;
    0 < R → R < Real.pi → Metric.closedBall (0 : Z) R ⊆ Dc →
    0 < r → r < R/5 →
    ∀ (degree order : ℕ),
      let Weak := CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
        F g Dref.val b μ (fun _ => 1) degree order;
      let jet := CovariantWeakSobolev.weakJetLpMap (n := 4) (V := W)
        F g Dref.val b μ (fun _ => 1) degree order;
      ∀ T : Weak,
        (∀ j, ∀ᵐ x ∂μ, x.val ∉ K r → T.val j x = 0) →
        ∃ v : ℕ → ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref degree order,
          (∀ n x, x.val ∉ K (3*r) → (v n).val.val x = 0) ∧
          (∀ n j, ∀ᵐ x ∂μ, x.val ∉ K (3*r) →
            (ASDDomains.jetMap E J S.atlas g μ Aref Dref degree order (v n)).ofLp j x = 0) ∧
          Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref degree order (v n))
            atTop (𝓝 (jet T))


section OrderedAxisJets

private abbrev Coord := EuclideanSpace ℝ (Fin 4)
private abbrev AxisCoeff (rank : ℕ) := EuclideanSpace ℝ (Fin rank)

private abbrev flat (B : Set Coord) := (volume : Measure Coord).restrict B
private abbrev weighted (B : Set Coord) (ρ : Coord → ℝ) :=
  (flat B).withDensity (fun x => ENNReal.ofReal (ρ x))
private abbrev dir (i : Fin 4) : Coord := EuclideanSpace.single i (1 : ℝ)

open private deckAct from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores

private abbrev AxisTensor (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (p : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin p => Coord) A

private abbrev AxisIndex (rank p : ℕ) := TensorHSReadout.Index 4 rank p

private abbrev axisBasis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem axisCoord_surjective {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank p : ℕ} (b : OrthonormalBasis (Fin rank) ℝ A) :
    Function.Surjective (TensorHSReadout.coord (p := p) axisBasis b) := by
  classical
  intro z
  let value (a : Fin p → Fin 4) := b.repr.symm (WithLp.toLp 2 (fun j => z (a, j)))
  let coord (i : Fin 4) : Coord →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (axisBasis.toBasis.coord i)
  let T : AxisTensor A p :=
    ∑ a : Fin p → Fin 4, (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) (value a)).compContinuousLinearMap (fun j => coord (a j))
  have hcoord (i j : Fin 4) : coord i (axisBasis j) = if j = i then 1 else 0 := by
    simp [coord, Module.Basis.coord_apply, eq_comm]
  have hT (a : Fin p → Fin 4) : T (fun j => axisBasis (a j)) = value a := by
    simp only [T, sum_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, hcoord]
    calc
      _ = (∏ j : Fin p, if a j = a j then (1 : ℝ) else 0) • value a := by
        apply Finset.sum_eq_single a
        · intro c _ hca
          have hn : ∃ j, a j ≠ c j := by
            by_contra hn
            apply hca
            funext j
            exact (not_ne_iff.mp (fun hj => hn ⟨j, hj⟩)).symm
          obtain ⟨j, hj⟩ := hn
          have hz : (∏ j : Fin p, if a j = c j then (1 : ℝ) else 0) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ j)
            simp [hj]
          rw [hz, zero_smul]
        · simp
      _ = _ := by simp
  refine ⟨T, ?_⟩
  apply PiLp.ext
  rintro ⟨a, i⟩
  rw [TensorHSReadout.coord_apply, hT, real_inner_comm, ← b.repr_apply_apply]
  simp [value]

private def axisCoordEquiv {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank : ℕ} (p : ℕ) (b : OrthonormalBasis (Fin rank) ℝ A) :
    AxisTensor A p ≃ₗ[ℝ] EuclideanSpace ℝ (AxisIndex rank p) :=
  LinearEquiv.ofBijective (TensorHSReadout.coord (p := p) axisBasis b)
    ⟨TensorHSReadout.coord_injective axisBasis b, axisCoord_surjective b⟩

private def moveTensor {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℕ}
    (e : Coord ≃ₗᵢ[ℝ] Coord) (a : A ≃ₗᵢ[ℝ] A) (T : AxisTensor A p) : AxisTensor A p :=
  a.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (T.compContinuousLinearMap (fun _ => e.symm.toContinuousLinearEquiv.toContinuousLinearMap))

private theorem moveTensor_apply {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℕ}
    (e : Coord ≃ₗᵢ[ℝ] Coord) (a : A ≃ₗᵢ[ℝ] A) (T : AxisTensor A p) (v : Fin p → Coord) :
    moveTensor e a T v = a (T (fun j => e.symm (v j))) := rfl

private def moveTensorEquiv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℕ}
    (e : Coord ≃ₗᵢ[ℝ] Coord) (a : A ≃ₗᵢ[ℝ] A) : AxisTensor A p ≃ₗ[ℝ] AxisTensor A p where
  toFun := moveTensor e a
  invFun := moveTensor e.symm a.symm
  left_inv T := by ext1 v; simp [moveTensor_apply]
  right_inv T := by ext1 v; simp [moveTensor_apply]
  map_add' T S := by ext1 v; simp [moveTensor_apply, map_add]
  map_smul' c T := by ext1 v; simp [moveTensor_apply, map_smul]

private theorem moveTensor_preserves_coordinate_norm {A : Type} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] {rank p : ℕ} (b : OrthonormalBasis (Fin rank) ℝ A)
    (e : Coord ≃ₗᵢ[ℝ] Coord) (a : A ≃ₗᵢ[ℝ] A) (T : AxisTensor A p) :
    ‖TensorHSReadout.coord axisBasis b (moveTensor e a T)‖ = ‖TensorHSReadout.coord axisBasis b T‖ := by
  let b' := axisBasis.map e.symm
  have hsq : ‖TensorHSReadout.coord axisBasis b (moveTensor e a T)‖ ^ 2 =
      ‖TensorHSReadout.coord b' b T‖ ^ 2 := by
    rw [TensorHSReadout.coord_norm_sq, TensorHSReadout.coord_norm_sq]
    apply Finset.sum_congr rfl
    intro i _
    simp [moveTensor_apply, b']
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact he.trans (TensorHSBasisChange.coord_norm_basis_independent b' axisBasis b b T)

private def packedAxisCoord {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank : ℕ} (p : ℕ) (b : OrthonormalBasis (Fin rank) ℝ A) :
    AxisTensor A p ≃ₗ[ℝ] AxisCoeff (Fintype.card (AxisIndex rank p)) :=
  (axisCoordEquiv p b).trans
    (((EuclideanSpace.basisFun (AxisIndex rank p) ℝ).reindex (Fintype.equivFin _)).repr.toLinearEquiv)

private def orderedTensorDeck {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank : ℕ} (p : ℕ) (b : OrthonormalBasis (Fin rank) ℝ A)
    (e : Coord ≃ₗᵢ[ℝ] Coord) (a : A ≃ₗᵢ[ℝ] A) :
    AxisCoeff (Fintype.card (AxisIndex rank p)) ≃ₗᵢ[ℝ] AxisCoeff (Fintype.card (AxisIndex rank p)) where
  toLinearEquiv := (packedAxisCoord p b).symm.trans ((moveTensorEquiv (p := p) e a).trans (packedAxisCoord p b))
  norm_map' x := by
    let y := (packedAxisCoord p b).symm x
    have ex : packedAxisCoord p b y = x := (packedAxisCoord p b).apply_symm_apply _
    rw [← ex]
    change ‖packedAxisCoord p b (moveTensorEquiv e a ((packedAxisCoord p b).symm (packedAxisCoord p b y)))‖ =
      ‖packedAxisCoord p b y‖
    rw [(packedAxisCoord p b).symm_apply_apply]
    change ‖((EuclideanSpace.basisFun (AxisIndex rank p) ℝ).reindex (Fintype.equivFin _)).repr
      (TensorHSReadout.coord axisBasis b (moveTensor e a y))‖ =
      ‖((EuclideanSpace.basisFun (AxisIndex rank p) ℝ).reindex (Fintype.equivFin _)).repr
        (TensorHSReadout.coord axisBasis b y)‖
    simp only [LinearIsometryEquiv.norm_map]
    exact moveTensor_preserves_coordinate_norm b e a y


private theorem orderedTensorDeck_value {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank p : ℕ} (b : OrthonormalBasis (Fin rank) ℝ A)
    (e : Coord ≃ₗᵢ[ℝ] Coord) (a : A ≃ₗᵢ[ℝ] A) (T : AxisTensor A p) :
    orderedTensorDeck p b e a (packedAxisCoord p b T) = packedAxisCoord p b (moveTensor e a T) := by
  change packedAxisCoord p b (moveTensor e a ((packedAxisCoord p b).symm (packedAxisCoord p b T))) = _
  rw [(packedAxisCoord p b).symm_apply_apply]

private def simultaneousTensorDeck {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {rank : ℕ} (p : ℕ) (b : OrthonormalBasis (Fin rank) ℝ A) :
    ((Coord ≃ₗᵢ[ℝ] Coord) × (A ≃ₗᵢ[ℝ] A)) →*
      ((Coord ≃ₗᵢ[ℝ] Coord) ×
        (AxisCoeff (Fintype.card (AxisIndex rank p)) ≃ₗᵢ[ℝ] AxisCoeff (Fintype.card (AxisIndex rank p)))) where
  toFun g := (g.1, orderedTensorDeck p b g.1 g.2)
  map_one' := by
    apply Prod.ext
    · rfl
    · apply LinearIsometryEquiv.ext
      intro x
      obtain ⟨T, rfl⟩ := (packedAxisCoord p b).surjective x
      change orderedTensorDeck p b 1 1 (packedAxisCoord p b T) = packedAxisCoord p b T
      rw [orderedTensorDeck_value]
      congr 1
  map_mul' g h := by
    apply Prod.ext
    · rfl
    · apply LinearIsometryEquiv.ext
      intro x
      obtain ⟨T, rfl⟩ := (packedAxisCoord p b).surjective x
      change orderedTensorDeck p b (g.1 * h.1) (g.2 * h.2) (packedAxisCoord p b T) =
        orderedTensorDeck p b g.1 g.2 (orderedTensorDeck p b h.1 h.2 (packedAxisCoord p b T))
      simp only [orderedTensorDeck_value]
      apply congrArg (packedAxisCoord p b)
      ext1 v
      have hSymm (z : Coord) : (g.1 * h.1).symm z = h.1.symm (g.1.symm z) := by
        apply (g.1 * h.1).injective
        rw [LinearIsometryEquiv.apply_symm_apply]
        change z = g.1 (h.1 (h.1.symm (g.1.symm z)))
        simp only [LinearIsometryEquiv.apply_symm_apply]
      simp only [moveTensor_apply, hSymm]
      rfl

/-- The spatial action is the actual original deck rotation. The other
component acts on the adjoint value and on every original tensor slot. -/
private theorem actual_finite_tensor_deck
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk) (p : ℕ) :
    let A := ASDAdjoint.AdjointModel;
    let rank := Module.finrank ℝ A;
    let b := stdOrthonormalBasis ℝ A;
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
    let c := C.chart.chart.symm (Completion.surfaceMap disk s);
    let D := AxisCoeff (Fintype.card (AxisIndex rank p));
    ∃ (Gamma : Subgroup ((Coord ≃ₗᵢ[ℝ] Coord) × (D ≃ₗᵢ[ℝ] D))) (_ : Fintype Gamma),
      let Actual := fun (h : Gamma) (k : ℤ) =>
        (∀ z : Coord, h.val.1 z = ASDAdjoint.deckCoordinates ν k z) ∧
        h.val.2 = orderedTensorDeck p b h.val.1 (C.isotropy k);
      (∀ h : Gamma, ∃ k : ℤ, Actual h k) ∧
      (∀ k : ℤ, ∃ h : Gamma, Actual h k) ∧
      (∀ h : Gamma, h.val.1 c = c ∧ MapsTo (h.val.1 : Coord → Coord) U U) := by
  classical
  intro A rank b C U c D
  have hDeck :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      S s
  obtain ⟨_, _, _, Δ, instΔ, hEvery, hInteger, hMotion, _, _⟩ := hDeck
  let _ : Fintype Δ := instΔ
  let ψ : Δ →* ((Coord ≃ₗᵢ[ℝ] Coord) × (D ≃ₗᵢ[ℝ] D)) :=
    (simultaneousTensorDeck p b).comp Δ.subtype
  let Gamma := ψ.range
  let push : Δ →* Gamma := ψ.rangeRestrict
  have hSurj : Function.Surjective push := ψ.rangeRestrict_surjective
  let _ : Finite Gamma := Finite.of_surjective push hSurj
  refine ⟨Gamma, Fintype.ofFinite Gamma, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨a, rfl⟩ := hSurj h
    obtain ⟨k, hS, hA⟩ := hEvery a
    refine ⟨k, hS, ?_⟩
    change orderedTensorDeck p b a.val.1 a.val.2 = orderedTensorDeck p b a.val.1 (C.isotropy k)
    rw [LinearIsometryEquiv.ext hA]
  · intro k
    obtain ⟨a, hS, hA⟩ := hInteger k
    refine ⟨push a, hS, ?_⟩
    change orderedTensorDeck p b a.val.1 a.val.2 = orderedTensorDeck p b a.val.1 (C.isotropy k)
    rw [LinearIsometryEquiv.ext hA]
  · intro h
    obtain ⟨a, rfl⟩ := hSurj h
    exact hMotion a

private def originalAxisTensorLift
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) : AxisTensor ASDAdjoint.AdjointModel p :=
  (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((T (ASDAdjoint.coverPoint ν C.chart z)).compContinuousLinearMap
      (fun _ => ASDAdjoint.coverTangent ν C.chart z))

private theorem originalAxisTensorLift_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Coord) :
    originalAxisTensorLift E C T z v =
      C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := rfl

private theorem tensor_at_equal_base {M : Type*} (F : M → Type*) (p : ℕ)
    (T : ∀ q, (Fin p → Coord) → F q) {q q' : M} (h : q' = q)
    (a b : Fin p → Coord) (hab : a = b) : T q' a = h.symm ▸ T q b := by
  subst q'
  subst b
  rfl

private theorem originalAxisTensorLift_deck
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
    (e : Coord ≃ₗᵢ[ℝ] Coord) (k : ℤ) (he : ∀ z : Coord, e z = ASDAdjoint.deckCoordinates ν k z)
    (z w : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (hw : w.val = e z.val) :
    originalAxisTensorLift E C T w = moveTensor e (C.isotropy k) (originalAxisTensorLift E C T z) := by
  have hwk : w.val = ASDAdjoint.deckCoordinates ν k z.val := hw.trans (he z.val)
  have hbase : ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z := by
    apply Subtype.ext
    change ASDGeometry.uniformizingMap G ν C.chart w.val =
      ASDGeometry.uniformizingMap G ν C.chart z.val
    rw [hwk, C.deck_base k z.val z.property.1]
  have hDeriv (v : Coord) : fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val v = e v := by
    rw [← funext he]
    exact congrArg (fun f : Coord →L[ℝ] Coord => f v)
      (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := z.val)).fderiv
  ext1 v
  rw [moveTensor_apply, originalAxisTensorLift_value, originalAxisTensorLift_value]
  let a (j : Fin p) : Coord := ASDAdjoint.coverTangent ν C.chart w (v j)
  let b (j : Fin p) : Coord := ASDAdjoint.coverTangent ν C.chart z (e.symm (v j))
  have ha : a = b := by
    funext j
    have hd := OriginalASDDataToCoulombQuotient.original_cover_tangent_deck
      E C k z w hwk hbase (e.symm (v j))
    rw [hDeriv, LinearIsometryEquiv.apply_symm_apply] at hd
    exact hd
  have hT := tensor_at_equal_base (ASDAdjoint.Fiber E) p
    (fun q u => T q u) hbase a b ha
  change C.fiberIsometry w (T (ASDAdjoint.coverPoint ν C.chart w) a) =
    C.isotropy k (C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z) b))
  rw [hT]
  exact C.deck_fibers k z w hwk hbase (T (ASDAdjoint.coverPoint ν C.chart z) b)

namespace CovariantAxisRecursion

variable {tensorRank : ℕ}

private abbrev EndCoeff (tensorRank : ℕ) := (AxisCoeff tensorRank) →L[ℝ] (AxisCoeff tensorRank)
private abbrev Dir := Fin 4
private abbrev Slots (k : ℕ) := Fin k → Dir
private abbrev Family (tensorRank : ℕ) := ∀ k : ℕ, Slots k → Coord → (AxisCoeff tensorRank)
private abbrev Connection (tensorRank : ℕ) := Dir → Coord → (EndCoeff tensorRank)
private abbrev Tangent := Coord → Dir → Dir → Dir → ℝ
private abbrev dir (i : Dir) : Coord := EuclideanSpace.single i 1
private abbrev delta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Dir) (v : Coord → F) (x : Coord) := fderiv ℝ v x (dir i)
private abbrev TestOn (S : Set Coord) (v : Coord → (AxisCoeff tensorRank)) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ S
private abbrev weightedDelta (ρ : Coord → ℝ) (i : Dir) (v : Coord → (AxisCoeff tensorRank)) (x : Coord) :=
  delta i v x + (delta i ρ x / ρ x) • v x
private abbrev pair (M : Measure Coord) (f g : Coord → (AxisCoeff tensorRank)) :=
  ∫ x, inner ℝ (f x) (g x) ∂M



private theorem pair_left {M : Measure Coord} {f f' g : Coord → (AxisCoeff tensorRank)}
    (h : f =ᵐ[M] f') : pair M f g = pair M f' g :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun a => inner ℝ a (g x)) hx)

private abbrev correction (C : (Connection tensorRank)) (Γ : Tangent) (k : ℕ) (i : Dir)
    (w : Slots k) (T : Slots k → (AxisCoeff tensorRank)) (x : Coord) :=
  C i x (T w) -
    ∑ l : Fin k, ∑ j : Dir, Γ x i (w l) j • T (Function.update w l j)

private abbrev CovWeak (M : Measure Coord) (ρ : Coord → ℝ) (S : Set Coord)
    (C : (Connection tensorRank)) (Γ : Tangent) (m : ℕ) (T : (Family tensorRank)) :=
  ∀ k, k < m → ∀ (i : Dir) (w : Slots k) (v : Coord → (AxisCoeff tensorRank)), TestOn S v →
    pair M (T (k+1) (Fin.cons i w)) v =
      -pair M (T k w) (weightedDelta ρ i v) +
        pair M (fun x => correction C Γ k i w (fun a => T k a x) x) v

private def covDerivative (C : (Connection tensorRank)) (Γ : Tangent) :
    (k : ℕ) → (Coord → (AxisCoeff tensorRank)) → Slots k → Coord → (AxisCoeff tensorRank)
  | 0, v, _ => v
  | k+1, v, w => fun x =>
      delta (w 0) (covDerivative C Γ k v (Fin.tail w)) x +
        correction C Γ k (w 0) (Fin.tail w) (fun a => covDerivative C Γ k v a x) x

private theorem covDerivative_eq_natRec (C : Connection tensorRank) (Γ : Tangent) :
    ∀ k, covDerivative C Γ k =
      Nat.rec (motive := fun j => (Coord → AxisCoeff tensorRank) → Slots j → Coord → AxisCoeff tensorRank)
        (fun v _ => v)
        (fun j prev v w x =>
          fderiv ℝ (prev v (Fin.tail w)) x (dir (w 0)) +
            correction C Γ j (w 0) (Fin.tail w) (fun a => prev v a x) x) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v w x
    rw [covDerivative, ih]

end CovariantAxisRecursion


private abbrev NativeChartTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set Coord) (v : Coord → F) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U


namespace NativeOrderedTensor

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

open private weightedDir_test from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart

open CovariantAxisRecursion
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev adjRank := Module.finrank ℝ Adj
private abbrev adjBasis : OrthonormalBasis (Fin adjRank) ℝ Adj :=
  stdOrthonormalBasis ℝ Adj

private local instance axisTensorFiniteDimensional (p : ℕ) :
    FiniteDimensional ℝ (AxisTensor Adj p) :=
  FiniteDimensional.of_injective (axisCoordEquiv p adjBasis).toLinearMap
    (axisCoordEquiv p adjBasis).injective

private abbrev pack (p : ℕ) :
    AxisTensor Adj p ≃L[ℝ] AxisCoeff (Fintype.card (AxisIndex adjRank p)) :=
  (packedAxisCoord p adjBasis).toContinuousLinearEquiv

private def appendSlots {A : Type*} {p : ℕ} :
    (k : ℕ) → (Fin k → A) → (Fin p → A) → Fin (CovariantSobolev.tensorRank p k) → A
  | 0, _, a => a
  | k+1, w, a => Fin.cons (w 0) (appendSlots k (Fin.tail w) a)

private theorem appendSlots_cons {A : Type*} {p k : ℕ} (i : A) (w : Fin k → A)
    (a : Fin p → A) :
    appendSlots (k+1) (Fin.cons i w) a = Fin.cons i (appendSlots k w a) := rfl

private theorem appendSlots_map {A B : Type*} {p : ℕ} (f : A → B) (k : ℕ)
    (w : Fin k → A) (a : Fin p → A) :
    f ∘ appendSlots k w a = appendSlots k (f ∘ w) (f ∘ a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    refine Fin.cases rfl (fun l => ?_) j
    exact congrFun (ih (Fin.tail w)) l

private theorem appendSlots_injective_value {A B : Type*} {p k : ℕ}
    {f g : (Fin (CovariantSobolev.tensorRank p k) → A) → B}
    (h : ∀ w : Fin k → A, ∀ a : Fin p → A, f (appendSlots k w a) = g (appendSlots k w a)) :
    f = g := by
  induction k with
  | zero =>
    funext v
    exact h Fin.elim0 v
  | succ k ih =>
    funext v
    change (Fin (CovariantSobolev.tensorRank p k + 1) → A) at v
    have hh := ih (f := fun w => f (Fin.cons (v 0) w)) (g := fun w => g (Fin.cons (v 0) w))
      (fun w a => h (Fin.cons (v 0) w) a)
    simpa only [Fin.cons_self_tail] using congrFun hh (Fin.tail v)

private def tailTensor {p : ℕ} :
    (k : ℕ) → (Fin k → Coord) →
      AxisTensor Adj (CovariantSobolev.tensorRank p k) →L[ℝ] AxisTensor Adj p
  | 0, _ => ContinuousLinearMap.id ℝ _
  | k+1, w =>
    (tailTensor k (Fin.tail w)).comp
      (((ContinuousLinearMap.apply ℝ (AxisTensor Adj (CovariantSobolev.tensorRank p k))) (w 0)).comp
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (CovariantSobolev.tensorRank p k+1) => Coord) Adj).toContinuousLinearMap)

private theorem tailTensor_value {p : ℕ} (k : ℕ) (w : Fin k → Coord)
    (T : AxisTensor Adj (CovariantSobolev.tensorRank p k)) (v : Fin p → Coord) :
    tailTensor k w T v = T (appendSlots k w v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tailTensor k (Fin.tail w)
      ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (CovariantSobolev.tensorRank p k+1) => Coord) Adj) T (w 0)) v = _
    rw [ih]
    rfl

private def packedTail {p : ℕ} (k : ℕ) (w : Fin k → Fin 4) :
    AxisTensor Adj (CovariantSobolev.tensorRank p k) →L[ℝ]
      AxisCoeff (Fintype.card (AxisIndex adjRank p)) :=
  (pack p).toContinuousLinearMap.comp (tailTensor k (axisBasis ∘ w))

private def packedConnection (p : ℕ)
    (B : Coord → Coord →L[ℝ] Adj →L[ℝ] Adj) (Γ : Coord → Coord →L[ℝ] Coord →L[ℝ] Coord)
    (i : Fin 4) (z : Coord) :
      AxisCoeff (Fintype.card (AxisIndex adjRank p)) →L[ℝ]
        AxisCoeff (Fintype.card (AxisIndex adjRank p)) :=
  (pack p).toContinuousLinearMap.comp
    (((originalCoverTensorLower p (B z) (Γ z)).flip (axisBasis i)).comp
      (pack p).symm.toContinuousLinearMap)

section PackedConnectionSmooth

attribute [local instance] originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace

private theorem packedConnection_smooth (p : ℕ) {U : Set Coord}
    {B : Coord → Coord →L[ℝ] Adj →L[ℝ] Adj}
    {Γ : Coord → Coord →L[ℝ] Coord →L[ℝ] Coord}
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (packedConnection p B Γ i) U := by
  apply contDiffOn_clm_apply.mpr
  intro a
  change ContDiffOn ℝ ∞ ((pack p) ∘ (fun z => originalCoverTensorLower p (B z) (Γ z) ((pack p).symm a) (axisBasis i))) U
  apply (pack p).contDiff.comp_contDiffOn
  have hSmooth := original_cover_tensor_lower_smooth p U B Γ hB hΓ
  have hApply : ContDiffOn ℝ ∞
      (fun z => originalCoverTensorLower p (B z) (Γ z) ((pack p).symm a)) U :=
    hSmooth.clm_apply contDiffOn_const
  exact hApply.clm_apply contDiffOn_const

end PackedConnectionSmooth


private theorem appendSlots_sum_update {A H : Type*} [AddCommMonoid H] {p : ℕ}
    (k : ℕ) (w : Fin k → A) (a : Fin p → A) (J : A → A)
    (f : (Fin (CovariantSobolev.tensorRank p k) → A) → H) :
    (∑ l : Fin (CovariantSobolev.tensorRank p k),
      f (Function.update (appendSlots k w a) l (J (appendSlots k w a l)))) =
    (∑ l : Fin k, f (appendSlots k (Function.update w l (J (w l))) a)) +
      ∑ l : Fin p, f (appendSlots k w (Function.update a l (J (a l)))) := by
  induction k with
  | zero => simp [appendSlots, CovariantSobolev.tensorRank]
  | succ k ih =>
    have h0 (w : Fin (k+1) → A) (y : A) : Function.update w 0 y = Fin.cons y (Fin.tail w) := by
      rw [← Fin.update_cons_zero, Fin.cons_self_tail]
    have hs {n : ℕ} (x : A) (t : Fin n → A) (l : Fin n) (y : A) :
        Function.update (Fin.cons x t : Fin (n+1) → A) l.succ y = Fin.cons x (Function.update t l y) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Function.update_of_ne (Fin.succ_ne_zero l).symm, Fin.cons_zero]
      · by_cases hj : j = l <;> simp [hj]
    change (∑ l : Fin (CovariantSobolev.tensorRank p k + 1),
      f (Function.update (Fin.cons (w 0) (appendSlots k (Fin.tail w) a)) l
        (J ((Fin.cons (w 0) (appendSlots k (Fin.tail w) a) :
          Fin (CovariantSobolev.tensorRank p k + 1) → A) l)))) = _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, hs]
    have hh := ih (Fin.tail w) (fun t => f (Fin.cons (w 0) t))
    rw [hh]
    have hzero : appendSlots (k+1) (Function.update w 0 (J (w 0))) a =
        Fin.cons (J (w 0)) (appendSlots k (Fin.tail w) a) := by
      rw [h0, appendSlots_cons]
    have hsucc (l : Fin k) :
        appendSlots (k+1) (Function.update w l.succ (J (w l.succ))) a =
          Fin.cons (w 0) (appendSlots k
            (Function.update (Fin.tail w) l (J (w l.succ))) a) := by
      have hhead : Function.update w l.succ (J (w l.succ)) 0 = w 0 :=
        Function.update_of_ne (Fin.succ_ne_zero l).symm _ _
      change (Fin.cons (Function.update w l.succ (J (w l.succ)) 0)
        (appendSlots k (Fin.tail (Function.update w l.succ (J (w l.succ)))) a) :
          Fin (CovariantSobolev.tensorRank p k + 1) → A) = _
      rw [hhead, Fin.tail_update_succ]
    simp_rw [hzero, hsucc]
    simp only [appendSlots, Fin.tail, add_assoc]

open private coordinate_expansion multilinear_update_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCorrectionsCommuteWithTheActualCover

private theorem packedTail_coord {p k : ℕ} (w : Fin k → Fin 4)
    (T : AxisTensor Adj (CovariantSobolev.tensorRank p k)) (v : Fin p → Coord) :
    (pack p).symm (packedTail k w T) v = T (appendSlots k (axisBasis ∘ w) v) := by
  exact congrArg (fun U : AxisTensor Adj p => U v) ((pack p).symm_apply_apply _) |>.trans
    (tailTensor_value k (axisBasis ∘ w) T v)

private def christoffelCoefficients
    (Γ : Coord → Coord →L[ℝ] Coord →L[ℝ] Coord) (z : Coord)
    (i j l : Fin 4) : ℝ := (Γ z (axisBasis i) (axisBasis j)).ofLp l

private theorem christoffelCoefficients_smooth {U : Set Coord}
    {Γ : Coord → Coord →L[ℝ] Coord →L[ℝ] Coord} (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (christoffelCoefficients Γ) U := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  apply contDiffOn_pi.mpr
  intro l
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) l).contDiff.comp_contDiffOn
    ((hΓ.clm_apply contDiffOn_const).clm_apply contDiffOn_const)




private def derivativeSlot {p : ℕ} : (k : ℕ) → Fin k → Fin (CovariantSobolev.tensorRank p k)
  | 0, l => Fin.elim0 l
  | k+1, l =>
    (show Fin (CovariantSobolev.tensorRank p k + 1) from Fin.cases (0 : Fin (CovariantSobolev.tensorRank p k + 1)) (fun j => (derivativeSlot k j).succ) l)

private theorem appendSlots_update {A : Type*} {p : ℕ} (k : ℕ)
    (w : Fin k → A) (v : Fin p → A) (l : Fin k) (y : A) :
    appendSlots k (Function.update w l y) v =
      Function.update (appendSlots k w v) (derivativeSlot (p := p) k l) y := by
  induction k with
  | zero => exact Fin.elim0 l
  | succ k ih =>
    refine Fin.cases ?_ (fun l => ?_) l
    · simp only [derivativeSlot, Fin.cases_zero, appendSlots, Function.update_self, Fin.update_cons_zero]
      rw [show Fin.tail (Function.update w 0 y) = Fin.tail w from by
        funext j; simp [Fin.tail, Function.update_of_ne]]
    · simp only [derivativeSlot, Fin.cases_succ, appendSlots, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero _).symm, ih]
      funext j
      refine Fin.cases ?_ (fun a => ?_) j
      · simp only [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero]
      · by_cases h : a = derivativeSlot (p := p) k l <;> simp [h]

private theorem packed_derivativeSlot_value {p k : ℕ}
    (Γ : Coord → Coord →L[ℝ] Coord →L[ℝ] Coord)
    (z : Coord) (i : Fin 4) (w : Fin k → Fin 4) (l : Fin k) (v : Fin p → Coord)
    (T : AxisTensor Adj (CovariantSobolev.tensorRank p k)) :
    T (appendSlots k (Function.update (axisBasis ∘ w) l
      (Γ z (axisBasis i) (axisBasis (w l)))) v) =
    ∑ j : Fin 4, christoffelCoefficients Γ z i (w l) j •
      T (appendSlots k (axisBasis ∘ Function.update w l j) v) := by
  have hArg (j : Fin 4) :
      axisBasis ∘ Function.update w l j = Function.update (axisBasis ∘ w) l (axisBasis j) := by
    funext a
    by_cases h : a = l <;> simp [h, Function.comp_apply]
  simp_rw [hArg, appendSlots_update]
  have hSum : Γ z (axisBasis i) (axisBasis (w l)) =
      ∑ j : Fin 4, christoffelCoefficients Γ z i (w l) j • axisBasis j :=
    by simpa only [EuclideanSpace.basisFun_apply,christoffelCoefficients] using
      (coordinate_expansion (Γ z (axisBasis i) (axisBasis (w l)))).symm
  rw [hSum]
  exact multilinear_update_sum T _ _ _ _

private theorem packed_lower_value {p k : ℕ}
    (B : Coord → Coord →L[ℝ] Adj →L[ℝ] Adj)
    (Γ : Coord → Coord →L[ℝ] Coord →L[ℝ] Coord)
    (z : Coord) (i : Fin 4) (w : Fin k → Fin 4)
    (T : AxisTensor Adj (CovariantSobolev.tensorRank p k)) :
    correction (packedConnection p B Γ) (christoffelCoefficients Γ) k i w
      (fun a => packedTail k a T) z =
    packedTail k w (originalCoverTensorLower (CovariantSobolev.tensorRank p k)
      (B z) (Γ z) T (axisBasis i)) := by
  apply (pack p).symm.injective
  apply ContinuousMultilinearMap.ext
  intro v
  have hBase := original_cover_tensor_lower_value p (B z) (Γ z)
    (tailTensor k (axisBasis ∘ w) T) (axisBasis i) v
  have hFull := original_cover_tensor_lower_value (CovariantSobolev.tensorRank p k)
    (B z) (Γ z) T (axisBasis i) (appendSlots k (axisBasis ∘ w) v)
  rw [packedTail_coord, hFull]
  have hB : (pack p).symm (packedConnection p B Γ i z (packedTail k w T)) v =
      originalCoverTensorLower p (B z) (Γ z) (tailTensor k (axisBasis ∘ w) T)
        (axisBasis i) v := by
    change (pack p).symm (pack p (originalCoverTensorLower p (B z) (Γ z)
      ((pack p).symm (pack p (tailTensor k (axisBasis ∘ w) T))) (axisBasis i))) v = _
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  simp only [correction, map_sub, map_sum, map_smul, sub_apply,
    sum_apply, smul_apply, hB, hBase,
    tailTensor_value, packedTail_coord]
  rw [appendSlots_sum_update k (axisBasis ∘ w) v (Γ z (axisBasis i)) T]
  simp_rw [Function.comp_apply, packed_derivativeSlot_value]
  abel



private def packIso (p : ℕ) :
    EuclideanSpace ℝ (AxisIndex adjRank p) ≃ₗᵢ[ℝ]
      AxisCoeff (Fintype.card (AxisIndex adjRank p)) :=
  ((EuclideanSpace.basisFun (AxisIndex adjRank p) ℝ).reindex (Fintype.equivFin _)).repr

private def baseSlotEmbed (p : ℕ) (a : Fin p → Fin 4) :
    Adj →L[ℝ] AxisCoeff (Fintype.card (AxisIndex adjRank p)) :=
  (packIso p).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (∑ l : Fin adjRank,
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin adjRank => ℝ) l).comp
        adjBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap).smulRight
          (EuclideanSpace.single (a,l) 1))

private theorem pack_eq_baseSlot_sum (p : ℕ) (T : AxisTensor Adj p) :
    pack p T = ∑ a : Fin p → Fin 4, baseSlotEmbed p a (T (axisBasis ∘ a)) := by
  have h₁ : pack p T = packIso p (TensorHSReadout.coord axisBasis adjBasis T) := rfl
  rw [h₁]
  classical
  apply (packIso p).symm.injective
  rw [(packIso p).symm_apply_apply, map_sum]
  have hEmb (a : Fin p → Fin 4) :
      (packIso p).symm (baseSlotEmbed p a (T (axisBasis ∘ a))) =
        ∑ l : Fin adjRank, ((adjBasis.repr (T (axisBasis ∘ a))).ofLp l) •
          (EuclideanSpace.single (a,l) 1 : EuclideanSpace ℝ (AxisIndex adjRank p)) := by
    change (packIso p).symm (packIso p _) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    change (∑ l : Fin adjRank,
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin adjRank => ℝ) l).comp
        adjBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap).smulRight
          (EuclideanSpace.single (a,l) 1)) (T (axisBasis ∘ a)) = _
    rw [_root_.sum_apply]; rfl
  simp_rw [hEmb]
  rw [← Fintype.sum_prod_type']
  let out := TensorHSReadout.coord axisBasis adjBasis T
  change out = _
  conv_lhs => rw [← (EuclideanSpace.basisFun (AxisIndex adjRank p) ℝ).sum_repr out]
  apply Finset.sum_congr rfl
  intro δ _
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  change (TensorHSReadout.coord axisBasis adjBasis T δ) •
      (EuclideanSpace.single δ 1 : EuclideanSpace ℝ (AxisIndex adjRank p)) =
    ((adjBasis.repr (T (axisBasis ∘ δ.1))).ofLp δ.2) •
      (EuclideanSpace.single δ 1 : EuclideanSpace ℝ (AxisIndex adjRank p))
  rw [TensorHSReadout.coord_apply, adjBasis.repr_apply_apply, real_inner_comm]; rfl


private theorem packedTail_eq_baseSlot_sum {p : ℕ} (k : ℕ) (w : Fin k → Fin 4)
    (T : AxisTensor Adj (CovariantSobolev.tensorRank p k)) :
    packedTail k w T =
      ∑ a : Fin p → Fin 4, baseSlotEmbed p a
        (T (axisBasis ∘ appendSlots k w a)) := by
  change pack p (tailTensor k (axisBasis ∘ w) T) = _
  rw [pack_eq_baseSlot_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [tailTensor_value, appendSlots_map]

private theorem packedTail_complete {p k : ℕ}
    {T U : AxisTensor Adj (CovariantSobolev.tensorRank p k)}
    (h : ∀ w : Fin k → Fin 4, packedTail k w T = packedTail k w U) : T = U := by
  apply (TensorHSReadout.coord_injective axisBasis adjBasis)
  apply PiLp.ext
  rintro ⟨v,l⟩
  simp only [TensorHSReadout.coord_apply]
  suffices hValue : (fun w : Fin (CovariantSobolev.tensorRank p k) → Fin 4 => T (axisBasis ∘ w)) =
      fun w => U (axisBasis ∘ w) by
    change inner ℝ (T (axisBasis ∘ v)) (adjBasis l) =
      inner ℝ (U (axisBasis ∘ v)) (adjBasis l)
    rw [congrFun hValue v]
  apply appendSlots_injective_value
  intro w a
  simp only [appendSlots_map]
  exact (packedTail_coord w T _).symm.trans
    ((congrArg (fun c => (pack p).symm c (axisBasis ∘ a)) (h w)).trans (packedTail_coord w U _))

private def packedTailFamily (p k : ℕ) :
    AxisTensor Adj (CovariantSobolev.tensorRank p k) →L[ℝ]
      ((Fin k → Fin 4) → AxisCoeff (Fintype.card (AxisIndex adjRank p))) :=
  ContinuousLinearMap.pi (fun w => packedTail k w)

private noncomputable def assemblePackedTail (p k : ℕ) :
    ((Fin k → Fin 4) → AxisCoeff (Fintype.card (AxisIndex adjRank p))) →L[ℝ]
      AxisTensor Adj (CovariantSobolev.tensorRank p k) :=
  (packedTailFamily p k).toLinearMap.leftInverse.toContinuousLinearMap

private theorem assemblePackedTail_apply (p k : ℕ)
    (T : AxisTensor Adj (CovariantSobolev.tensorRank p k)) :
    assemblePackedTail p k (fun w => packedTail k w T) = T := by
  have hKer : LinearMap.ker (packedTailFamily p k).toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro u v huv
    apply packedTail_complete
    intro w
    exact congrFun huv w
  exact LinearMap.leftInverse_apply_of_inj hKer T



private abbrev packedAxisSlot (p : ℕ) :=
  AxisCoeff (Fintype.card (AxisIndex adjRank p))

private def packedSlotInclusion (p k : ℕ) (w : Fin k → Fin 4) :
    packedAxisSlot p →L[ℝ] AxisTensor Adj (CovariantSobolev.tensorRank p k) :=
  (assemblePackedTail p k).comp
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin k → Fin 4 => packedAxisSlot p) w)

private def assemblePackedL2 (p k : ℕ) (μ : Measure Coord)
    (T : (Fin k → Fin 4) → Lp (packedAxisSlot p) 2 μ) :
    Lp (AxisTensor Adj (CovariantSobolev.tensorRank p k)) 2 μ :=
  ∑ w : Fin k → Fin 4, ContinuousLinearMap.compLp (σ := RingHom.id ℝ)
    (E := packedAxisSlot p) (F := AxisTensor Adj (CovariantSobolev.tensorRank p k))
    (p := 2) (μ := μ) (packedSlotInclusion p k w) (T w)

private theorem assemblePackedL2_spec (p k : ℕ) (μ : Measure Coord) :
    Continuous (assemblePackedL2 p k μ) ∧
      ∀ T : (Fin k → Fin 4) → Lp (packedAxisSlot p) 2 μ,
        (fun z => assemblePackedL2 p k μ T z) =ᵐ[μ]
          fun z => assemblePackedTail p k (fun w => T w z) := by
  exact _root_.KnotHolonomy.ProofExecution20261113.OriginalASDOrderedAxisSlotsTransferTheirActualTestsAndAssembleInL2.the_same_ordered_slot_map_assembles_the_actual_L2_classes
      p k (Fintype.card (AxisIndex adjRank p)) μ (assemblePackedTail p k)

private theorem assemblePackedL2_ae (p k : ℕ) (μ : Measure Coord)
    (T : (Fin k → Fin 4) → Lp (packedAxisSlot p) 2 μ) :
    (fun z => assemblePackedL2 p k μ T z) =ᵐ[μ]
      (fun z => assemblePackedTail p k (fun w => T w z)) :=
  (assemblePackedL2_spec p k μ).2 T

private theorem assemblePackedL2_continuous (p k : ℕ) (μ : Measure Coord) :
    Continuous (assemblePackedL2 p k μ) :=
  (assemblePackedL2_spec p k μ).1

private theorem memLp_axis_evaluation {q : ℕ} {μ : Measure Coord}
    {G : Coord → AxisTensor Adj q} (hG : MemLp G 2 μ) (x : Fin q → Coord) :
    MemLp (fun z => G z x) 2 μ := by
  let eval : AxisTensor Adj q →L[ℝ] Adj :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => Coord) Adj x
  exact ContinuousLinearMap.comp_memLp' (E := AxisTensor Adj q) (F := Adj)
    (σ := RingHom.id ℝ) (p := 2) (μ := μ) eval hG

private theorem packed_covariant_tests_of_all_slots
    (μ : Measure Coord) [IsFiniteMeasure μ] (ρ : Coord → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hPos : ∀ z, 0 < ρ z) (Ω : Set Coord)
    (p m : ℕ) (B : Coord → Coord →L[ℝ] Adj →L[ℝ] Adj)
    (Γ : Coord → Coord →L[ℝ] Coord →L[ℝ] Coord)
    (F : ∀ k : ℕ, Coord → AxisTensor Adj (CovariantSobolev.tensorRank p k))
    (hF : ∀ k, k ≤ m → MemLp (F k) 2 μ)
    (hLower : ∀ k, k < m → ∀ i : Fin 4,
      MemLp (fun z => originalCoverTensorLower (CovariantSobolev.tensorRank p k)
        (B z) (Γ z) (F k z) (axisBasis i)) 2 μ)
    (hSlot : ∀ k, k < m → ∀ (i : Fin 4) (w : Fin (CovariantSobolev.tensorRank p k) → Fin 4)
      (v : Coord → Adj), NativeChartTest Ω v →
        (∫ z, inner ℝ (F (k+1) z (axisBasis ∘ Fin.cons i w)) (v z) ∂μ) =
        -(∫ z, inner ℝ (F k z (axisBasis ∘ w))
          (fderiv ℝ v z (axisBasis i) + (fderiv ℝ ρ z (axisBasis i) / ρ z) • v z) ∂μ) +
        (∫ z, inner ℝ (originalCoverTensorLower (CovariantSobolev.tensorRank p k)
          (B z) (Γ z) (F k z) (axisBasis i) (axisBasis ∘ w)) (v z) ∂μ)) :
    CovWeak μ ρ Ω (packedConnection p B Γ) (christoffelCoefficients Γ) m
      (fun k w z => packedTail k w (F k z)) := by
  intro k hk i w v hv
  let A := baseSlotEmbed p
  let lower (z : Coord) := originalCoverTensorLower (CovariantSobolev.tensorRank p k)
    (B z) (Γ z) (F k z) (axisBasis i)
  let U (a : Fin p → Fin 4) (z : Coord) :=
    F (k+1) z (axisBasis ∘ Fin.cons i (appendSlots k w a))
  let V (a : Fin p → Fin 4) (z : Coord) :=
    F k z (axisBasis ∘ appendSlots k w a)
  let L (a : Fin p → Fin 4) (z : Coord) :=
    lower z (axisBasis ∘ appendSlots k w a)
  have hU (a : Fin p → Fin 4) : MemLp (U a) 2 μ :=
    memLp_axis_evaluation (hF (k+1) hk) (axisBasis ∘ Fin.cons i (appendSlots k w a))
  have hV (a : Fin p → Fin 4) : MemLp (V a) 2 μ :=
    memLp_axis_evaluation (hF k hk.le) (axisBasis ∘ appendSlots k w a)
  have hL (a : Fin p → Fin 4) : MemLp (L a) 2 μ :=
    memLp_axis_evaluation (hLower k hk i) (axisBasis ∘ appendSlots k w a)
  have hDir : (axisBasis i : Coord) = EuclideanSpace.single i 1 :=
    EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  have hRow (a : Fin p → Fin 4) (t : Coord → Adj) (ht : ContDiff ℝ ∞ t)
      (hCompact : HasCompactSupport t) (hSupport : tsupport t ⊆ Ω) :
      (∫ z, inner ℝ (U a z) (t z) ∂μ) =
        -(∫ z, inner ℝ (V a z) (fderiv ℝ t z (EuclideanSpace.single i 1) +
          (fderiv ℝ ρ z (EuclideanSpace.single i 1) / ρ z) • t z) ∂μ) +
        (∫ z, inner ℝ (L a z) (t z) ∂μ) := by
    rw [← hDir]
    exact hSlot k hk i (appendSlots k w a) t ⟨ht, hCompact, hSupport⟩
  have hURead (z : Coord) : (∑ a, A a (U a z)) =
      packedTail (k+1) (Fin.cons i w) (F (k+1) z) := by
    simp only [A, U, packedTail_eq_baseSlot_sum, appendSlots_cons]
  have hVRead (z : Coord) : (∑ a, A a (V a z)) =
      packedTail k w (F k z) :=
    (packedTail_eq_baseSlot_sum k w (F k z)).symm
  have hLRead (z : Coord) : (∑ a, A a (L a z)) =
      correction (packedConnection p B Γ) (christoffelCoefficients Γ) k i w
        (fun a => packedTail k a (F k z)) z := by
    calc
      _ = packedTail k w (lower z) := (packedTail_eq_baseSlot_sum k w (lower z)).symm
      _ = _ := (packed_lower_value B Γ z i w (F k z)).symm
  have h := _root_.KnotHolonomy.ProofExecution20261113.OriginalASDOrderedAxisSlotsTransferTheirActualTestsAndAssembleInL2.the_original_ordered_weak_tests_pack_with_the_same_finite_rows
      p (Fintype.card (AxisIndex adjRank p)) μ ρ hρ hPos Ω i
      A U V L hU hV hL hRow v hv.1 hv.2.1 hv.2.2
  simpa only [hURead, hVRead, hLRead, pair, weightedDelta, delta, dir] using h

private theorem packed_covDerivative_reads_shifted_family (p : ℕ)
    (c : Coord) (U : Set Coord) (hU : IsOpen U)
    (B : Coord → Coord →L[ℝ] Adj →L[ℝ] Adj)
    (Γ : Coord → Coord →L[ℝ] Coord →L[ℝ] Coord)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (v : Coord → AxisCoeff (Fintype.card (AxisIndex adjRank p)))
    (hv : ContDiff ℝ ∞ v) :
    let F := fun x : Coord => (pack p).symm (v (x-c));
    let C := packedConnection p (fun z => B (c+z)) (fun z => Γ (c+z));
    let G := christoffelCoefficients (fun z => Γ (c+z));
    ∀ k (w : Fin k → Fin 4) z,
      c+z ∈ U →
      covDerivative C G k v w z =
        packedTail k w (originalCoverCovariantTensorJetFamily p F B Γ k (c+z)) := by
  intro F C G k
  have hF : ContDiff ℝ ∞ F := (pack p).symm.contDiff.comp (hv.comp (contDiff_id.sub contDiff_const))
  let family := originalCoverCovariantTensorJetFamily p F B Γ
  have hFamily (j : ℕ) : ContDiffOn ℝ ∞ (family j) U :=
    original_cover_covariant_tensor_jet_family_smooth p U hU F B Γ hF.contDiffOn hB hΓ j
  induction k with
  | zero =>
    intro w z hz
    change v z = pack p ((pack p).symm (v (c + z - c)))
    rw [show c + z - c = z by abel, ContinuousLinearEquiv.apply_symm_apply]
  | succ k ih =>
    intro w z hz
    let i := w 0
    let a := Fin.tail w
    let L := packedTail (p := p) k a
    have ha : covDerivative C G k v a =ᶠ[𝓝 z]
        (fun x => L (family k (c+x))) := by
      have hShift : Tendsto (fun x : Coord => c + x) (𝓝 z) (𝓝 (c + z)) :=
        (continuous_const.add continuous_id).continuousAt
      filter_upwards [hShift.eventually (hU.mem_nhds hz)] with x hx
      exact ih a x hx
    have hd₀ : DifferentiableAt ℝ (family k) (c+z) :=
      ((hFamily k).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hD : fderiv ℝ (fun x => L (family k (c+x))) z =
        L.comp (fderiv ℝ (family k) (c+z)) := by
      have hShift : HasFDerivAt (fun x : Coord => c+x) (ContinuousLinearMap.id ℝ Coord) z :=
        (hasFDerivAt_id z).const_add c
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
        (L.hasFDerivAt.comp z (hd₀.hasFDerivAt.comp z hShift)).fderiv
    rw [covDerivative]
    change (fderiv ℝ (covDerivative C G k v a) z (CovariantAxisRecursion.dir i) +
      correction C G k i a (fun b => covDerivative C G k v b z) z) =
      packedTail (k + 1) w (family (k + 1) (c + z))
    have hi : axisBasis i = CovariantAxisRecursion.dir i :=
      EuclideanSpace.basisFun_apply (Fin 4) ℝ i
    rw [← hi, ha.fderiv_eq, hD]
    simp_rw [ih _ _ hz]
    have hL := packed_lower_value (p := p) (fun x => B (c+x)) (fun x => Γ (c+x))
      z i a (family k (c+z))
    rw [hL]
    apply (pack p).symm.injective
    apply ContinuousMultilinearMap.ext
    intro u
    simp only [ContinuousLinearMap.comp_apply, map_add, add_apply,
      packedTail_coord, L, i, a, appendSlots]
    change _ = originalCoverCovariantTensorStep (CovariantSobolev.tensorRank p k)
      (family k) B Γ (c+z) (Fin.cons (axisBasis (w 0)) (appendSlots k (axisBasis ∘ Fin.tail w) u))
    rw [original_cover_covariant_tensor_step_value, original_cover_tensor_lower_value]
    abel


end NativeOrderedTensor


namespace NativePhysicalReadout

open scoped MatrixOrder

open CovariantSobolev
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev nr := Module.finrank ℝ Adj
private abbrev b := ASDDomains.coefficientBasis

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem smooth_tensor_with_borel_fields_has_measurable_readout
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    let W := ASDAdjoint.Fiber E;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace M := borel M;
    let V := TangentSpace (𝓡 4) (M := M);
    (∀ a : M, @Measurable M (Adj →L[ℝ] Adj) (borel M) (borel _)
      (fun q => ((trivializationAt Adj W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Adj W a).symmL ℝ q))) →
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p), SmoothTensor Adj T →
    ∀ (X : Fin p → VectorField (n := 4) (M := M)),
      (∀ i, @Measurable M (TangentBundle (𝓡 4) M) (borel M) (borel _)
        (fun q => ⟨q,X i q⟩)) →
      @Measurable M Adj (borel M) (borel Adj)
        (fun q => (trivializationAt Adj W q).continuousLinearMapAt ℝ q (T q (fun j => X j q))) := by
  classical
  intro G M E J W
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace Coord := borel Coord
  let _ : BorelSpace Coord := ⟨rfl⟩
  let _ : MeasurableSpace Adj := borel Adj
  let _ : BorelSpace Adj := ⟨rfl⟩
  let _ : MeasurableSpace (Adj →L[ℝ] Adj) := borel _
  let _ : BorelSpace (Adj →L[ℝ] Adj) := ⟨rfl⟩
  let _ : MeasurableSpace (TangentBundle (𝓡 4) M) := borel _
  let _ : BorelSpace (TangentBundle (𝓡 4) M) := ⟨rfl⟩
  intro V hFrame p T hT X hX
  let adj (a : M) := trivializationAt Adj W a
  let tan (a : M) := trivializationAt Coord V a
  let U (a : M) : Set M := (adj a).baseSet ∩ (tan a).baseSet
  have hU (a : M) : IsOpen (U a) := (adj a).open_baseSet.inter (tan a).open_baseSet
  have hUself (a : M) : a ∈ U a :=
    ⟨mem_baseSet_trivializationAt Adj W a,mem_baseSet_trivializationAt Coord V a⟩
  let f (q : M) := (adj q).continuousLinearMapAt ℝ q (T q (fun j => X j q))
  have hLocal (a : M) : CountableBorelPatch.LocalMeasurable (U a) f := by
    change Measurable (fun q : U a => f q.val)
    let fixed (q : U a) := (adj a).continuousLinearMapAt ℝ q.val (T q.val (fun j => X j q.val))
    let tangentRead (j : Fin p) (q : U a) : Coord := ((tan a) ⟨q.val,X j q.val⟩).2
    have hTan (j : Fin p) : Measurable (tangentRead j) := by
      have hTotal : Measurable (fun q : U a =>
          (⟨q.val,X j q.val⟩ : TangentBundle (𝓡 4) M)) :=
        (hX j).comp measurable_subtype_coe
      have hMem (q : U a) : (⟨q.val,X j q.val⟩ : TangentBundle (𝓡 4) M) ∈ (tan a).source :=
        (tan a).mem_source.mpr q.property.2
      let U₀ : Set (TangentBundle (𝓡 4) M) := (tan a).source
      let toSource (q : U a) : U₀ := ⟨⟨q.val, X j q.val⟩, hMem q⟩
      let readSource (x : U₀) : Coord := ((tan a) x.val).2
      let _ : BorelSpace U₀ := Subtype.borelSpace (· ∈ U₀)
      have hSub : Measurable toSource := hTotal.subtype_mk
      have hCon : Continuous readSource := (tan a).continuousOn.domRestrict.snd
      let _ : OpensMeasurableSpace U₀ := BorelSpace.opensMeasurable
      have hRead : Measurable readSource := Continuous.measurable (f := readSource) hCon
      change Measurable (readSource ∘ toSource)
      exact hRead.comp hSub
    let Y (i : Fin 4) := (tan a).localFrame axisBasis.toBasis i
    have hY (i : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y i q⟩ : TangentBundle (𝓡 4) M)) (U a) :=
      ((tan a).contMDiffOn_localFrame_baseSet ∞ axisBasis.toBasis i).mono inter_subset_right
    let s (w : Fin p → Fin 4) (q : M) := T q (fun j => Y (w j) q)
    have hS (w : Fin p → Fin 4) : Continuous (fun q : U a => ((adj a) ⟨q.val,s w q.val⟩).2) := by
      have hM := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT
        (U a) (hU a) (fun j => Y (w j)) (fun j => hY (w j))
      exact ((adj a).continuousOn.comp_continuous hM.continuousOn.domRestrict
        (fun q => (adj a).mem_source.mpr q.property.1)).snd
    have hExpand (j : Fin p) (q : U a) : X j q.val =
        ∑ i : Fin 4, (tangentRead j q) i • Y i q.val := by
      let L := (tan a).continuousLinearEquivAt ℝ q.val q.property.2
      have hL : L (X j q.val) = tangentRead j q := by
        calc
          _ = (tan a).continuousLinearMapAt ℝ q.val (X j q.val) :=
            DFunLike.congr_fun
              (Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ q.property.2) _
          _ = _ := (tan a).continuousLinearMapAt_apply_of_mem ℝ q.property.2 _
      calc
        _ = L.symm (L (X j q.val)) := (L.symm_apply_apply _).symm
        _ = L.symm (∑ i : Fin 4, tangentRead j q i • axisBasis i) := by
          rw [hL]
          exact congrArg L.symm (axisBasis.toBasis.sum_repr _).symm
        _ = _ := by
          simp only [map_sum, map_smul]
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          simp only [Y, L, Trivialization.localFrame_apply_of_mem_baseSet _ _ q.property.2,
            Trivialization.basisAt, Module.Basis.map_apply]
          rfl
    have hFixedEq (q : U a) : fixed q =
        ∑ w : Fin p → Fin 4, (∏ j : Fin p, tangentRead j q (w j)) •
          ((adj a) ⟨q.val,s w q.val⟩).2 := by
      have hv (w : Fin p → Fin 4) : ((adj a) ⟨q.val,s w q.val⟩).2 =
          (adj a).continuousLinearMapAt ℝ q.val (s w q.val) :=
        ((adj a).continuousLinearMapAt_apply_of_mem ℝ q.property.1 _).symm
      simp only [hv, fixed]
      rw [funext (fun j => hExpand j q)]
      change (adj a).continuousLinearMapAt ℝ q.val ((T q.val).toMultilinearMap
        (fun j => ∑ i : Fin 4, tangentRead j q i • Y i q.val)) = _
      rw [MultilinearMap.map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [MultilinearMap.map_smul_univ, map_smul]
      rfl
    have hFixed : Measurable fixed := by
      simp_rw [funext hFixedEq]
      apply Finset.measurable_sum
      intro w _
      have hCoeff : Measurable (fun q : U a => ∏ j : Fin p, tangentRead j q (w j)) :=
        Finset.measurable_prod _ fun j _ =>
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) (w j)).continuous.measurable.comp
            (hTan j)
      exact hCoeff.smul (hS w).measurable
    have hTrans := (hFrame a).comp (measurable_subtype_coe (p := U a))
    have hm : Measurable (fun q : U a =>
        (((adj q.val).continuousLinearMapAt ℝ q.val).comp ((adj a).symmL ℝ q.val)) (fixed q)) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Adj) (F := Adj)).continuous.measurable.comp
        (hTrans.prodMk hFixed)
    convert hm using 1
    funext q
    simp only [f, fixed, ContinuousLinearMap.comp_apply, (adj a).symmL_continuousLinearMapAt q.property.1]
  obtain ⟨t,ht,hCover⟩ := (isLindelof_univ (X := M)).elim_countable_subcover U hU
    (fun q _ => mem_iUnion.mpr ⟨q,hUself q⟩)
  let _ : Countable t := ht.to_subtype
  have hUnion : (⋃ a : t, U a.val) = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hCover (mem_univ q))
    obtain ⟨hat,hq⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a,hat⟩,hq⟩
  intro B hB
  have hEq : f ⁻¹' B =
      ⋃ a : t, (Subtype.val : U a.val → M) '' ((fun x : U a.val => f x.val) ⁻¹' B) := by
    ext x
    constructor
    · intro hx
      have hu : x ∈ ⋃ a : t, U a.val := hUnion.symm ▸ mem_univ _
      obtain ⟨a,ha⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨a,⟨⟨x,ha⟩,hx,rfl⟩⟩
    · intro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      obtain ⟨y,hy,rfl⟩ := ha
      exact hy
  rw [hEq]
  exact MeasurableSet.iUnion fun a => (hU a.val).measurableSet.subtype_image ((hLocal a.val) hB)

private theorem eLpNorm_eq_restrict_of_ae_zero {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] {μ : Measure X} {U : Set X} (hU : MeasurableSet U)
    {f : X → V} (hzero : ∀ᵐ x ∂μ, x ∉ U → f x = 0) :
    eLpNorm f 2 μ = eLpNorm f 2 (μ.restrict U) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU]
  apply eLpNorm_congr_ae
  filter_upwards [hzero] with x h
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, h hx]

private theorem eLpNorm_le_on_physical_window {X P A V : Type*} [MeasurableSpace X]
    [MeasurableSpace P] [NormedAddCommGroup V] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {μ : Measure X} {m : Measure P} {U : Set X} {q : P → X}
    (hU : MeasurableSet U) (hq : AEMeasurable q m) (hMap : Measure.map q m = μ.restrict U)
    {f : X → V} (hfm : AEStronglyMeasurable f μ) (hz : ∀ᵐ x ∂μ, x ∉ U → f x = 0)
    {g : P → A} (hg : MemLp g 2 m) {C : ℝ}
    (hBound : ∀ᵐ x ∂m, ‖f (q x)‖ ≤ ‖C‖ * ‖g x‖) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal ‖C‖ * eLpNorm g 2 m := by
  have hf : AEStronglyMeasurable f (Measure.map q m) := by
    rw [hMap]
    exact hfm.mono_measure Measure.restrict_le_self
  rw [eLpNorm_eq_restrict_of_ae_zero hU hz, ← hMap, eLpNorm_map_measure hf hq,
    ofReal_norm, ← eLpNorm_const_smul C g 2 m]
  exact eLpNorm_mono_ae (hf.comp_aemeasurable hq) (hBound.mono fun x hx => by
    simpa only [Function.comp_apply, Pi.smul_apply, norm_smul] using hx)

private theorem memLp_of_physical_window {X P A V : Type*} [MeasurableSpace X]
    [MeasurableSpace P] [NormedAddCommGroup V] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {μ : Measure X} {m : Measure P} {U : Set X} {q : P → X}
    (hU : MeasurableSet U) (hq : AEMeasurable q m) (hMap : Measure.map q m = μ.restrict U)
    {f : X → V} (hfm : AEStronglyMeasurable f μ) (hz : ∀ᵐ x ∂μ, x ∉ U → f x = 0)
    {g : P → A} (hg : MemLp g 2 m) {C : ℝ}
    (hBound : ∀ᵐ x ∂m, ‖f (q x)‖ ≤ ‖C‖ * ‖g x‖) : MemLp f 2 μ := by
  exact lt_of_le_of_lt (eLpNorm_le_on_physical_window hU hq hMap hfm hz hg hBound)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

private theorem same_physical_class_converges {X P A V : Type*} [MeasurableSpace X]
    [MeasurableSpace P] [NormedAddCommGroup V] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {μ : Measure X} {m : Measure P} {U : Set X} {q : P → X}
    (hU : MeasurableSet U) (hq : AEMeasurable q m) (hMap : Measure.map q m = μ.restrict U)
    (f : ℕ → X → V) (F : X → V) (hf : ∀ n, MemLp (f n) 2 μ) (hF : MemLp F 2 μ)
    (g : ℕ → Lp A 2 m) (G : Lp A 2 m) (hConv : Tendsto g atTop (𝓝 G)) {C : ℝ}
    (hz : ∀ n, ∀ᵐ x ∂μ, x ∉ U → f n x - F x = 0)
    (hBound : ∀ n, ∀ᵐ z ∂m, ‖f n (q z) - F (q z)‖ ≤ ‖C‖ * ‖g n z - G z‖) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hF.toLp F)) := by
  have hb (n : ℕ) : ‖(hf n).toLp (f n) - hF.toLp F‖ ≤ ‖C‖ * ‖g n - G‖ := by
    have hM := ((hf n).sub hF).aestronglyMeasurable
    have hCoef : ∀ᵐ z ∂m, ‖f n (q z) - F (q z)‖ ≤ ‖C‖ * ‖(g n - G) z‖ := by
      filter_upwards [hBound n,Lp.coeFn_sub (g n) G] with z hz hsub
      rw [hsub]
      exact hz
    have hle := eLpNorm_le_on_physical_window hU hq hMap hM (hz n) (Lp.memLp (g n - G)) hCoef
    rw [← MemLp.toLp_sub, Lp.norm_toLp,Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg C),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top _)) hle
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp hConv
  have hh : Tendsto (fun n => ‖C‖ * ‖g n - G‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hn.const_mul ‖C‖
  exact squeeze_zero (fun _ => norm_nonneg _) hb hh



private theorem native_weighted_tensor_aestronglyMeasurable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    let E := S.bundle;
    let J := S.adjoint;
    let W := ASDAdjoint.Fiber E;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace M := borel M;
    let Tan := TangentSpace (𝓡 4) (M := M);
    (∀ a : M, @Measurable M (Adj →L[ℝ] Adj) (borel M) (borel _)
      (fun q => ((trivializationAt Adj W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Adj W a).symmL ℝ q))) →
    (∀ a : M, @Measurable M (Coord →L[ℝ] Coord) (borel M) (borel _)
      (fun q => ((trivializationAt Coord Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Coord Tan q).symmL ℝ q))) →
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p), SmoothTensor Adj T →
      AEStronglyMeasurable (CovariantWeakSobolev.weightedTensor Adj S.metricData.metric b
        (fun _ => 1) T) S.measure := by
  classical
  intro G M E J W
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace Adj := borel Adj
  let _ : BorelSpace Adj := ⟨rfl⟩
  intro Tan hAdj hTan p T hT
  let g := S.metricData.metric
  let F := CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) T
  let Gram : Matrix (Fin nr) (Fin nr) ℝ := fun i j => inner ℝ (b i) (b j)
  have hGram (q : M) : CovariantSobolev.fiberGram Adj (V := W) b q = Gram :=
    AdjointUnitaryFrame.fiberGram_eq_modelGram E J nr b q
  have hComp (γ : (Fin p → Fin 4) × Fin nr) : Measurable (fun q => F q γ) := by
    let X (j : Fin p) (q : M) := CovariantSobolev.metricFrame g q (γ.1 j)
    have hX (j : Fin p) := original_actual_preferred_CFC_metric_frame_measurable g hTan (γ.1 j)
    have hPref := smooth_tensor_with_borel_fields_has_measurable_readout S hAdj T hT X hX
    change Measurable (fun q => 1 * metricFiberCoefficient Adj b q (T q (fun j => X j q)) γ.2)
    simp only [one_mul, metricFiberCoefficient, hGram]
    apply Finset.measurable_sum
    intro l _
    have hCoord : Measurable (fun q => b.repr
        ((trivializationAt Adj W q).continuousLinearMapAt ℝ q (T q (fun j => X j q))) l) :=
      (b.coord l).toContinuousLinearMap.continuous.measurable.comp hPref
    have hRead (q : M) (v : W q) : CovariantSobolev.fiberCoordinates Adj q v =
        (trivializationAt Adj W q).continuousLinearMapAt ℝ q v :=
      DFunLike.congr_fun (Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _
        (mem_baseSet_trivializationAt Adj W q)) v
    have hFiberCoord : Measurable (fun q : M => b.repr
        (CovariantSobolev.fiberCoordinates Adj q (T q (fun j => X j q))) l) := by
      convert hCoord using 1
      funext q
      exact congrArg (fun a : Adj => b.repr a l) (hRead q _)
    exact hFiberCoord.const_mul (CFC.sqrt Gram γ.2 l)
  have hValue : F = fun q => ∑ γ : (Fin p → Fin 4) × Fin nr, F q γ • EuclideanSpace.single γ 1 := by
    funext q
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun ((Fin p → Fin 4) × Fin nr) ℝ).sum_repr (F q)).symm
  change AEStronglyMeasurable F S.measure
  rw [hValue]
  exact (Finset.measurable_sum _ (fun γ _ => (hComp γ).smul measurable_const)).aestronglyMeasurable

private theorem weighted_tensor_eq_CFC
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let E := S.bundle;
    let J := S.adjoint;
    let W := ASDAdjoint.Fiber E;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p) (x : ASDGeometry.Complement G),
      CovariantWeakSobolev.weightedTensor Adj S.metricData.metric b (fun _ => 1) T x =
        CFCMetricReadout.originalTensorReadout Adj S.metricData.metric x b (T x) := by
  intro G E J W
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro p T x
  rw [CFCMetricReadout.originalTensorReadout_full_value]
  ext i
  simp [CovariantWeakSobolev.weightedTensor]

private theorem weighted_jet_is_smooth_tensor_readout
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let E := S.bundle;
    let J := S.adjoint;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p) (hT : SmoothTensor Adj T) (k : ℕ),
      weightedJet Adj S.metricData.metric S.nativeAdjoint.val b (fun _ => 1) T k =
        CovariantWeakSobolev.weightedTensor Adj S.metricData.metric b (fun _ => 1)
          (AdjointHigherCovariantJets.smoothJetTensor E J S.metricData.metric S.reference.val.val
            S.nativeAdjoint T hT k) := by
  intro G E J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro p T hT k
  funext x
  ext i
  simp only [weightedJet, CovariantWeakSobolev.weightedTensor, WithLp.ofLp_toLp,
    AdjointHigherCovariantJets.smoothJetTensor_full_value E J S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT k x]


end NativePhysicalReadout

open NativeOrderedTensor NativePhysicalReadout
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open private original_cone_volume_density_contDiff from
  KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures
open private actual_split_axis closed_ball_in_box isometry_preserves_weighted_ball from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
open private memLp_bounded_operator translated_physical translated_ball
  toOriginalTest toOriginalTest_data translated_weightedDir weightedDir pair_translate_isometry from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCoverTestsGlueInTheirActualCenteredChart
open private base_deck from
  KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity

set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 4500000

section LocalityAndLinearity

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem covariant_germ_zero
    (A : CovariantDerivative (𝓡 n) F V) (σ : (x : M) → V x) {x : M}
    (hσ : ∀ᶠ y in 𝓝 x, σ y = 0) : A σ x = 0 := by
  have hd₀ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) (Bundle.zeroSection F V) x :=
    Bundle.mdifferentiableAt_zeroSection (IB := 𝓡 n) ℝ V
  have hsec : (fun y => (⟨y, σ y⟩ : TotalSpace F V)) =ᶠ[𝓝 x] Bundle.zeroSection F V := by
    filter_upwards [hσ] with y hy
    change (⟨y, σ y⟩ : TotalSpace F V) = ⟨y, 0⟩
    rw [hy]
  have hd := hd₀.congr_of_eventuallyEq hsec
  have ha := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd hd₀
    (Filter.univ_mem : Set.univ ∈ 𝓝 x) hσ
  change A σ x = A (0 : (y : M) → V y) x at ha
  rw [ha, CovariantDerivative.zero, Pi.zero_apply]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem jet_sections_zero_on_open
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    {O : Set M} (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) :
    ∀ (k : ℕ) (X : Fin (CovariantSobolev.tensorRank p k) →
        CovariantSobolev.VectorField (n := n) (M := M)) (x : M), x ∈ O →
      CovariantSobolev.iteratedCovariantJet F g A T k X x = 0 := by
  intro k
  induction k with
  | zero =>
    intro X x hx
    simp [CovariantSobolev.iteratedCovariantJet, hT x hx]
  | succ k ih =>
    intro X x hx
    let Y := fun i : Fin (CovariantSobolev.tensorRank p k) => X i.succ
    let σ := CovariantSobolev.iteratedCovariantJet F g A T k Y
    have hσ : ∀ᶠ y in 𝓝 x, σ y = 0 :=
      Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => ih Y y hy
    have ha := covariant_germ_zero A σ hσ
    let z₀ : Fin (CovariantSobolev.tensorRank p (k + 1)) := (0 : Fin (CovariantSobolev.tensorRank p k + 1))
    change A σ x (X z₀ x) - (∑ i,
      CovariantSobolev.iteratedCovariantJet F g A T k
        (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X z₀))) x) = 0
    rw [ha, zero_apply, Finset.sum_eq_zero (fun _ _ => ih _ x hx), sub_zero]

omit [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem weighted_jets_zero_on_open
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p r : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p) {O : Set M}
    (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) (j : ℕ) (x : M) (hx : x ∈ O) :
    CovariantSobolev.weightedJet F g A b (fun _ => 1) T j x = 0 := by
  apply WithLp.ofLp_injective 2
  funext a
  have hz : CovariantSobolev.jetAt F g A T j x (fun i =>
      CovariantSobolev.metricFrame g x (a.1 i)) = 0 :=
    jet_sections_zero_on_open g A T hO hT j _ x hx
  simp [CovariantSobolev.weightedJet, hz]

end LocalityAndLinearity



theorem the_same_compact_axis_weak_adjoint_jets_are_limits_of_the_actual_orbifold_core :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro J A W
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  intro Z g μ Aref Dref b hν hGeom FrameZ FrameTan FiberMap TangentMap hFrames
    s R r C U c coord Dc Φ Kphys hR hRπ hKR hr hr5 p m Weak jet T hSupport
  let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let D₀ := coord ⁻¹' U₀
  let radius := 3*r
  let Bc := Metric.ball (0 : Coord) radius
  let B := Metric.ball c radius
  let Q := Metric.closedBall (0 : Coord) r
  let QB := Metric.closedBall c radius
  let Wphys := (Φ ∘ coord) '' Bc
  let Ω : Set M := (Subtype.val : M → Completion.Ambient disk) ⁻¹' Wphys
  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
  let ρc := ρ ∘ coord
  let phys := weighted Bc ρc
  let Mcover := ((volume : Measure Coord).restrict B).withDensity (fun z => ENNReal.ofReal (ρ z))
  have hrad : 0 < radius := by dsimp [radius]; linarith
  have hLT : radius < R := by dsimp [radius]; linarith
  have hBall : B ⊆ U := fun z hz => by
    have hc : z - c ∈ Metric.closedBall (0 : Coord) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change dist z c < radius at hz
      rw [dist_eq_norm] at hz
      exact hz.le.trans hLT.le
    have h := hKR hc
    simpa [Dc,coord] using h
  have hQB : QB ⊆ U := fun z hz => by
    have hc : z - c ∈ Metric.closedBall (0 : Coord) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change dist z c ≤ radius at hz
      rw [dist_eq_norm] at hz
      exact hz.trans hLT.le
    have h := hKR hc
    simpa [Dc,coord] using h
  have hBc : Metric.closedBall (0 : Coord) radius ⊆ Dc :=
    (Metric.closedBall_subset_closedBall hLT.le).trans hKR
  have hQ : Q ⊆ Bc := Metric.closedBall_subset_ball (by dsimp [radius]; linarith)
  have hImageBall : coord '' Bc = B := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (translated_ball c radius x).mpr hx
    · intro hz
      refine ⟨z-c, (translated_ball c radius (z-c)).mp ?_, by simp [coord]⟩
      simpa [B, coord] using hz
  have hW : Wphys = Φ '' B := by
    calc
      Wphys = Φ '' (coord '' Bc) := (Set.image_image Φ coord Bc).symm
      _ = Φ '' B := congrArg (fun U => Φ '' U) hImageBall
  have hKsmall : Kphys r ⊆ Wphys := image_mono hQ
  have hWlarge : Wphys ⊆ Kphys radius := image_mono Metric.ball_subset_closedBall
  have hWindow :=
    (OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures.the_same_original_ordinary_and_axis_windows_have_their_nested_physical_measures
      S hν hGeom).2 s R r hR hRπ hKR hr hr5
  obtain ⟨q₀,_,hFixed,_,hD,hD₀,hDcross,hBaseCont,_,_,_,_,_,_,_,_,ρ',_,_,_, hRadiuses⟩ := hWindow
  let q (x : Coord) : M := if h : c+x ∈ U₀ then
    ASDAdjoint.coverPoint ν C.chart ⟨c+x,h⟩ else q₀
  obtain ⟨hWO,hΩ,hK,hSat,hSatK,hMeasure,hFinite,hq,hOff,hMap⟩ :=
    hRadiuses radius hrad (by dsimp [radius]; linarith)
  have hρeq : phys = ((volume : Measure Coord).withDensity (fun x => ENNReal.ofReal (ρ' x))).restrict Bc :=
    hMeasure.symm
  rw [← hρeq] at hFinite hq hOff hMap
  let _ : IsFiniteMeasure phys := ⟨hFinite⟩
  have hρSmooth : ContDiff ℝ ∞ ρ := original_cone_volume_density_contDiff ν (S.metricData.surfaceMetrics s)
  have hρPos (z : Coord) : 0 < ρ z := original_cone_volume_density_pos hν _ z
  have hCoordSmooth : ContDiff ℝ ∞ coord := contDiff_const.add contDiff_id
  have hρcSmooth : ContDiff ℝ ∞ ρc := hρSmooth.comp hCoordSmooth
  have hMP : MeasurePreserving coord phys Mcover := by
    change MeasurePreserving (fun z : Coord => c + z)
      (((volume : Measure Coord).restrict (Metric.ball 0 radius)).withDensity
        (fun z => ENNReal.ofReal (ρ (c + z))))
      (((volume : Measure Coord).restrict (Metric.ball c radius)).withDensity
        (fun z => ENNReal.ofReal (ρ z)))
    exact translated_physical (ρ := ρ) c radius hρSmooth.continuous
  let τ : Coord ≃ᵐ Coord := (Homeomorph.addLeft c).toMeasurableEquiv
  have hMP' : MeasurePreserving τ.symm Mcover phys := by
    have hτ : MeasurePreserving (τ : Coord → Coord) phys Mcover := hMP
    exact MeasurePreserving.symm τ hτ
  let qUn : Coord → M := q ∘ (τ.symm : Coord → Coord)
  have hqUn : AEMeasurable qUn Mcover := by
    have hq' : AEMeasurable q phys := hq
    exact hq'.comp_quasiMeasurePreserving hMP'.quasiMeasurePreserving
  have hMapUn : Measure.map qUn Mcover = μ.restrict Ω := by
    have hqMap : AEMeasurable q (Measure.map τ.symm Mcover) := by
      rw [hMP'.map_eq]
      exact hq
    change Measure.map (q ∘ τ.symm) Mcover = _
    rw [← AEMeasurable.map_map_of_aemeasurable hqMap hMP'.aemeasurable, hMP'.map_eq]
    exact hMap
  have hOffUn : ∀ᵐ z ∂Mcover, ∃ hz : z ∈ U₀, z ∈ QB ∧
      qUn z = ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩ := by
    filter_upwards [hMP'.quasiMeasurePreserving.ae hOff] with z hz
    have htz : coord (τ.symm z) = z := τ.apply_symm_apply z
    have ho : z ∈ U₀ := by
      have hm : coord (τ.symm z) ∈ U₀ := hz.1
      rwa [htz] at hm
    have hb : z ∈ QB := by
      rw [← htz]
      exact Metric.ball_subset_closedBall ((translated_ball c radius (τ.symm z)).mpr hz.2)
    refine ⟨ho,hb,?_⟩
    change q (τ.symm z) = _
    unfold q
    simp only [show c + τ.symm z = z from htz, dite_eq_left ho]
  have hSaturation (z : Coord) (hz : z ∈ U) : Φ z ∈ Φ '' B ↔ z ∈ B := by
    have hc : z-c ∈ Dc := by simpa [Dc,coord] using hz
    have hcoord : coord (z-c) = z := by dsimp [coord]; abel
    have hleft : (Φ ∘ coord) (z-c) = Φ z := congrArg Φ hcoord
    have hright : z-c ∈ Bc ↔ z ∈ B := by
      have hb : coord (z-c) ∈ B ↔ z-c ∈ Bc := translated_ball c radius (z-c)
      rw [hcoord] at hb
      exact hb.symm
    have hs : (Φ ∘ coord) (z-c) ∈ Wphys ↔ z-c ∈ Bc := hSat (z-c) hc
    rwa [hleft, hW, hright] at hs
  obtain ⟨D,gc,hConn,hMetric,hSmoothJetRead⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
  let Γ := originalCoverChristoffelLinear gc
  have hΓ : ContDiff ℝ ∞ Γ := original_cover_christoffel_linear_smooth gc
  let rank (j : ℕ) := CovariantSobolev.tensorRank p j
  let Tn (j : ℕ) : ASDAdjoint.CovariantTensor E (rank j) :=
    if hj : j ≤ m then T.val ⟨j,Nat.lt_succ_of_le hj⟩ else 0
  have hTn (j : ℕ) (hj : j ≤ m) : Tn j = T.val ⟨j,Nat.lt_succ_of_le hj⟩ := dite_eq_left hj
  have hWeakStep (k : ℕ) (hk : k < m) : CovariantWeakSobolev.WeakCovariantDerivative A g Dref.val b
      (Tn k) (Tn (k+1)) := by
    rw [hTn k hk.le,hTn (k+1) hk]
    exact T.property.2.1 ⟨k,hk⟩
  have hLocal (k : ℕ) (hk : k ≤ m) (a : M) (w : Fin (rank k) → Fin 4) (l : Fin (Module.finrank ℝ A)) :
      CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) A (V := W) a)
        (CovariantWeakSobolev.tensorCoefficient A b (Tn k) a w l) := by
    cases k with
    | zero =>
      rw [hTn 0 hk]
      exact T.property.1 a w l
    | succ k => exact (hWeakStep k hk).2.1 a w l
  let F (k : ℕ) : Coord → AxisTensor A (rank k) :=
    originalActualOffAxisCoverTensor E J C (rank k) (Tn k)
  let F' (k : ℕ) : Coord → AxisTensor A (rank k) := F k ∘ coord
  have hNativeLp (k : ℕ) (hk : k ≤ m) :
      MemLp (CovariantWeakSobolev.weightedTensor A g b (fun _ => 1) (Tn k)) 2 μ := by
    rw [hTn k hk]
    exact T.property.2.2 ⟨k,Nat.lt_succ_of_le hk⟩
  obtain ⟨hFLp,hWeakUn⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover.the_same_physical_weak_adjoint_jets_have_their_actual_cover_tests_and_l2
      S hν hGeom s gc hMetric D hConn c radius hQB ρ hρSmooth hρPos
      qUn Ω hqUn hMapUn hOffUn p m Tn hWeakStep hLocal hNativeLp
  have hFLp' (k : ℕ) (hk : k ≤ m) : MemLp (F' k) 2 phys := by
    have hNative : MemLp (F k) 2 Mcover := hFLp k hk
    exact hNative.comp_measurePreserving hMP
  let split := originalActualComplexNormalSplit
  let Punctured := {x : Coord | x ∈ Bc ∧ (WithLp.ofLp (split x)).2 ≠ 0}
  have hCenter : ASDGeometry.normalProjection c = 0 := by
    have hs := S.atlas.covers_surface s
    have hc := C.chart.chart.map_target hs
    exact (original_normal_projection_zero_iff c).2
      ((C.chart.surface_iff c hc).1 ⟨s,(C.chart.chart.right_inv hs).symm⟩)
  have hPunctImage : coord '' Punctured ⊆ B ∩ U₀ := by
    rintro _ ⟨z,hz,rfl⟩
    have hb : coord z ∈ B := (translated_ball c radius z).2 hz.1
    refine ⟨hb,?_⟩
    change coord z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq ν C.chart]
    refine ⟨hBall hb,?_⟩
    change ASDGeometry.normalProjection (c+z) ≠ 0
    rw [map_add,hCenter,zero_add]
    intro h
    have hh : z ∈ {x : Coord | ASDGeometry.normalProjection x = 0} := h
    rw [← actual_split_axis] at hh
    exact hz.2 hh
  let D' := D ∘ coord
  let Γ' := Γ ∘ coord
  have hLowerLp k (hk : k < m) i : MemLp (fun z => originalCoverTensorLower (rank k)
      (D' z) (Γ' z) (F' k z) (axisBasis i)) 2 phys := by
    let _ : FiniteDimensional ℝ (AxisTensor A (rank k)) :=
      NativeOrderedTensor.axisTensorFiniteDimensional (rank k)
    let _ : NormedAddCommGroup (Coord →L[ℝ] AxisTensor A (rank k)) :=
      ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    let lower (z : Coord) : AxisTensor A (rank k) →L[ℝ]
        Coord →L[ℝ] AxisTensor A (rank k) :=
      originalCoverTensorLower (rank k) (D' z) (Γ' z)
    have hC : ContDiffOn ℝ ∞ (fun x => (lower x).flip (axisBasis i)) Dc := by
      have hD' : ContDiffOn ℝ ∞ D' Dc := hConn.1.comp hCoordSmooth.contDiffOn (fun _ h => h)
      have hΓ' : ContDiffOn ℝ ∞ Γ' Dc := (hΓ.comp hCoordSmooth).contDiffOn
      have hSmoothLower :=
        original_cover_tensor_lower_smooth (rank k) Dc D' Γ' hD' hΓ'
      apply contDiffOn_clm_apply.mpr
      intro P
      change ContDiffOn ℝ ∞ (fun x => lower x P (axisBasis i)) Dc
      exact (hSmoothLower.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have hClosure : closure Bc ⊆ Metric.closedBall (0 : Coord) radius :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hCpt : IsCompact (closure Bc) := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hClosure
    exact memLp_bounded_operator Metric.isOpen_ball (hOff.mono fun _ h => h.2) hCpt
      (hC.continuousOn.mono (hClosure.trans hBc)) (hFLp' k hk.le)
  have hPackedWeak : CovariantAxisRecursion.CovWeak phys ρc Punctured
      (packedConnection p D' Γ') (christoffelCoefficients Γ') m
      (fun k w z => packedTail k w (F' k z)) := by
    apply packed_covariant_tests_of_all_slots phys ρc hρcSmooth (fun _ => hρPos _) Punctured
      p m D' Γ' F' hFLp' hLowerLp
    intro k hk i w v hv
    let iso := LinearIsometryEquiv.refl ℝ A
    let t := toOriginalTest c iso v
    have ht := toOriginalTest_data c iso hPunctImage hv
    have hDtest (z : Coord) : weightedDir ρ i t (c+z) = iso.symm (weightedDir ρc i v z) :=
      translated_weightedDir c iso hρSmooth hv.1 i z
    have hTest (z : Coord) : t (c+z) = iso.symm (v z) := by
      change iso.symm (v (c+z-c)) = _
      rw [show c+z-c=z by abel]
    have hw :
        (∫ z, inner ℝ (F (k+1) z (axisBasis ∘ Fin.cons i w)) (t z) ∂Mcover) =
        -(∫ z, inner ℝ (F k z (axisBasis ∘ w)) (weightedDir ρ i t z) ∂Mcover) +
        (∫ z, inner ℝ
          (originalCoverTensorLower (rank k) (D z) (Γ z) (F k z) (axisBasis i)
            (axisBasis ∘ w)) (t z) ∂Mcover) := by
      simpa only [weightedDir, EuclideanSpace.basisFun_apply] using
        (hWeakUn k hk i w t ht.1 ht.2.1 ht.2.2)
    have h₁ := pair_translate_isometry c iso hMP (fun z => F (k+1) z (axisBasis ∘ Fin.cons i w)) t v hTest
    have h₂ := pair_translate_isometry c iso hMP (fun z => F k z (axisBasis ∘ w))
      (weightedDir ρ i t) (weightedDir ρc i v) hDtest
    have h₃ := pair_translate_isometry c iso hMP
      (fun z => originalCoverTensorLower (rank k) (D z) (Γ z) (F k z) (axisBasis i) (axisBasis ∘ w))
      t v hTest
    have hDir (z : Coord) :
        fderiv ℝ v z (axisBasis i) + (fderiv ℝ ρc z (axisBasis i) / ρc z) • v z =
          weightedDir ρc i v z :=
      congrArg (fun d : Coord => fderiv ℝ v z d + (fderiv ℝ ρc z d / ρc z) • v z)
        (EuclideanSpace.basisFun_apply (Fin 4) ℝ i)
    have hDirIntegral :
        (∫ z, inner ℝ (F' k z (axisBasis ∘ w))
          (fderiv ℝ v z (axisBasis i) + (fderiv ℝ ρc z (axisBasis i) / ρc z) • v z) ∂phys) =
        (∫ z, inner ℝ (F' k z (axisBasis ∘ w)) (weightedDir ρc i v z) ∂phys) :=
      integral_congr_ae (Eventually.of_forall fun z =>
        congrArg (fun d : A => inner ℝ (F' k z (axisBasis ∘ w)) d) (hDir z))
    exact h₁.trans (hw.trans
      (congrArg₂ (fun a b : ℝ => -a + b) (hDirIntegral.trans h₂).symm h₃.symm))


  let slotRank := Fintype.card (AxisIndex (Module.finrank ℝ A) p)
  let Rw (j : ℕ) (w : Fin j → Fin 4) (z : Coord) := packedTail j w (F' j z)
  have hRwMem (j : ℕ) (hj : j ≤ m) (w : Fin j → Fin 4) : MemLp (Rw j w) 2 phys :=
    (packedTail j w).comp_memLp' (hFLp' j hj)
  let L (j : ℕ) (w : Fin j → Fin 4) : Lp (AxisCoeff slotRank) 2 phys :=
    if hj : j ≤ m then (hRwMem j hj w).toLp (Rw j w) else 0
  have hL (j : ℕ) (hj : j ≤ m) (w : Fin j → Fin 4) :
      (fun z => L j w z) =ᵐ[phys] Rw j w := by
    rw [show L j w = (hRwMem j hj w).toLp (Rw j w) from dite_eq_left hj]
    exact (hRwMem j hj w).coeFn_toLp
  have hLWeak : CovariantAxisRecursion.CovWeak phys ρc Punctured
      (packedConnection p D' Γ') (christoffelCoefficients Γ') m (fun j w z => L j w z) := by
    intro j hj i w v hv
    have h := hPackedWeak j hj i w v hv
    have hc : (fun z => CovariantAxisRecursion.correction (packedConnection p D' Γ')
        (christoffelCoefficients Γ') j i w (fun a => L j a z) z) =ᵐ[phys]
        (fun z => CovariantAxisRecursion.correction (packedConnection p D' Γ')
        (christoffelCoefficients Γ') j i w (fun a => Rw j a z) z) := by
      filter_upwards [ae_all_iff.2 (fun a => hL j hj.le a)] with z hz
      simp only [hz]
    rw [CovariantAxisRecursion.pair_left (hL (j+1) hj _),
      CovariantAxisRecursion.pair_left (hL j hj.le w), CovariantAxisRecursion.pair_left hc]
    exact h
  have hSupportL (j : ℕ) (hj : j ≤ m) (w : Fin j → Fin 4) :
      ∀ᵐ z ∂phys, z ∉ Q → L j w z = 0 := by
    have hmapped : ∀ᵐ x ∂Measure.map q phys, x.val ∉ Kphys r → Tn j x = 0 := by
      rw [hMap,hTn j hj]
      exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le
        (hSupport ⟨j,Nat.lt_succ_of_le hj⟩)
    filter_upwards [ae_of_ae_map hq hmapped, hOff, hL j hj w] with z hT hz hLz hZ
    have hU0 : c+z ∈ U₀ := hz.1
    have hBase : (q z).val = Φ (c+z) := by simp only [q,dite_eq_left hU0]; rfl
    have hOutside : (q z).val ∉ Kphys r := by
      rw [hBase]
      intro h
      apply hZ
      have hRadii := hRadiuses r hr (by linarith)
      exact (hRadii.2.2.2.2.1 z (hDcross hz.1)).mp h
    have hZero := hT hOutside
    rw [hLz]
    change packedTail j w (F j (c+z)) = 0
    have hFz : F j (c+z) = 0 := by
      ext1 v
      rw [original_actual_off_axis_cover_tensor_full_value E J C _ (Tn j) ⟨c+z,hU0⟩]
      have hqz : q z = ASDAdjoint.coverPoint ν C.chart ⟨c+z,hU0⟩ := dite_eq_left hU0
      have hCoverZero : Tn j (ASDAdjoint.coverPoint ν C.chart ⟨c+z,hU0⟩) = 0 :=
        hqz ▸ hZero
      rw [hCoverZero]
      simp
    rw [hFz,map_zero]
  obtain ⟨Gamma,instG,hEvery,hInteger,hAction⟩ := actual_finite_tensor_deck S s p
  let _ : Fintype Gamma := instG
  have hShift (h : Gamma) (z : Coord) : c + h.val.1 z = h.val.1 (c+z) := by
    rw [map_add,(hAction h).1]
  have hDensityInv (h : Gamma) (z : Coord) : ρc (h.val.1 z) = ρc z := by
    obtain ⟨k,hk,_⟩ := hEvery h
    change ρ (c+h.val.1 z) = ρ (c+z)
    rw [hShift,hk]
    simp only [ρ,originalConeVolumeDensity,base_deck]
  have hPres (h : Gamma) : MeasurePreserving (h.val.1 : Coord → Coord) phys phys :=
    isometry_preserves_weighted_ball h.val.1 radius hρcSmooth.continuous.measurable (hDensityInv h)
  have hRawDeck (h : Gamma) (z : Coord) (hz : c+z ∈ U₀) :
      Rw 0 Fin.elim0 (h.val.1 z) = h.val.2 (Rw 0 Fin.elim0 z) := by
    obtain ⟨k,hk,hRep⟩ := hEvery h
    let z0 : U₀ := ⟨c+z,hz⟩
    have hStep : c + h.val.1 z = ASDAdjoint.deckCoordinates ν k (c+z) :=
      (hShift h z).trans (hk (c+z))
    have hOffStep : c+h.val.1 z ∈ U₀ := by
      rw [hStep]
      exact ⟨C.deck_source k _ hz.1, by rw [C.deck_base k _ hz.1]; exact hz.2⟩
    let z1 : U₀ := ⟨c+h.val.1 z,hOffStep⟩
    have hz1 : z1.val = h.val.1 z0.val := hShift h z
    have hEq := originalAxisTensorLift_deck E C (Tn 0) h.val.1 k hk z0 z1 hz1
    have hValue (x : U₀) : F 0 x.val = originalAxisTensorLift E C (Tn 0) x := by
      ext1 v
      exact original_actual_off_axis_cover_tensor_full_value E J C p (Tn 0) x v
    change pack p (F 0 z1.val) = h.val.2 (pack p (F 0 z0.val))
    rw [hValue z1,hValue z0,hEq,hRep]
    exact (orderedTensorDeck_value (p := p)
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) h.val.1 (C.isotropy k)
      (originalAxisTensorLift E C (Tn 0) z0)).symm
  have hDeckInv (h : Gamma) :
      deckAct h (fun z => L 0 Fin.elim0 z) =ᵐ[phys] fun z => L 0 Fin.elim0 z := by
    have hc := (hPres h⁻¹).quasiMeasurePreserving.ae_eq_comp (hL 0 (Nat.zero_le m) Fin.elim0)
    have hOffInv := (hPres h⁻¹).quasiMeasurePreserving.ae hOff
    filter_upwards [hc,hOffInv,hL 0 (Nat.zero_le m) Fin.elim0] with z hc hz hLz
    change h.val.2 (L 0 Fin.elim0 ((h⁻¹ : Gamma).val.1 z)) = _
    rw [show L 0 Fin.elim0 ((h⁻¹ : Gamma).val.1 z) = Rw 0 Fin.elim0 ((h⁻¹ : Gamma).val.1 z) from hc,hLz]
    have hPoint : h.val.1 ((h⁻¹ : Gamma).val.1 z) = z := h.val.1.apply_symm_apply z
    have hv := hRawDeck h ((h⁻¹ : Gamma).val.1 z) hz.1
    rw [hPoint] at hv
    exact hv.symm
  have hΓ' : ContDiffOn ℝ ∞ Γ' Dc := (hΓ.comp hCoordSmooth).contDiffOn
  have hD' : ContDiffOn ℝ ∞ D' Dc := hConn.1.comp hCoordSmooth.contDiffOn (fun _ h => h)
  obtain ⟨v, Ja, hApp, hJa⟩ :=
    OriginalASDCompactCovariantAxisSlotsHaveOneSmoothDeckCore.the_same_supported_physical_covariant_axis_slots_have_one_smooth_deck_core
      slotRank Gamma radius hrad (closed_ball_in_box (hLT.trans hRπ)) split Q
      (isCompact_closedBall _ _) hQ ρc hρcSmooth.continuous.measurable hρcSmooth.contDiffOn
      hρcSmooth.continuous.continuousOn (fun _ _ => hρPos _) Dc hD hBc
      (packedConnection p D' Γ') (christoffelCoefficients Γ')
      (packedConnection_smooth p hD' hΓ') (christoffelCoefficients_smooth hΓ') m L
      hDeckInv hLWeak hSupportL
  let f (n : ℕ) (z : Coord) := (pack p).symm (v n (z-c))
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    (pack p).symm.contDiff.comp ((hApp n).1.comp (contDiff_id.sub contDiff_const))
  have hfSupport (n : ℕ) : tsupport (f n) ⊆ coord '' tsupport (v n) := by
    have hClosed := (Homeomorph.addLeft c).isClosedMap (tsupport (v n)) (isClosed_tsupport _)
    apply closure_minimal _ hClosed
    intro z hz
    refine ⟨z-c,subset_tsupport _ fun hv => hz ?_,by simp⟩
    exact show (pack p).symm (v n (z-c)) = 0 by rw [hv,map_zero]
  have hfB (n : ℕ) : tsupport (f n) ⊆ B := by
    rw [← hImageBall]
    exact (hfSupport n).trans (image_mono (hApp n).2.2.1)
  have hfCompact (n : ℕ) : HasCompactSupport (f n) :=
    ((hApp n).2.1.image hCoordSmooth.continuous).of_isClosed_subset (isClosed_tsupport _) (hfSupport n)
  have hfDeck (n : ℕ) (k : ℤ) (z : Coord) (a : Fin p → Coord) :
      f n (ASDAdjoint.deckCoordinates ν k z) (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (a i)) =
        C.isotropy k (f n z a) := by
    obtain ⟨h,hk,hRep⟩ := hInteger k
    have hFderiv : fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z =
        h.val.1.toContinuousLinearEquiv.toContinuousLinearMap := by
      rw [← funext hk]
      exact h.val.1.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
    have hd := congrFun ((hApp n).2.2.2 h) (h.val.1 (z-c))
    have hd' : v n (h.val.1 (z-c)) = h.val.2 (v n (z-c)) := by
      change h.val.2 (v n (h.val.1.symm (h.val.1 (z-c)))) = _ at hd
      rw [LinearIsometryEquiv.symm_apply_apply] at hd
      exact hd.symm
    have hSub : ASDAdjoint.deckCoordinates ν k z - c = h.val.1 (z-c) := by
      rw [← hk,map_sub,(hAction h).1]
    change (pack p).symm (v n (ASDAdjoint.deckCoordinates ν k z-c))
      (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (a i)) = _
    rw [hFderiv,hSub,hd']
    let P : AxisTensor A p := (pack p).symm (v n (z-c))
    have hPack : (pack p) P = v n (z-c) := (pack p).apply_symm_apply _
    have hDeckPacked : h.val.2 ((pack p) P) = (pack p) (moveTensor h.val.1 (C.isotropy k) P) := by
      rw [hRep]
      exact orderedTensorDeck_value (p := p)
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) h.val.1 (C.isotropy k) P
    have hDeckValue : h.val.2 (v n (z-c)) = (pack p) (moveTensor h.val.1 (C.isotropy k) P) :=
      (congrArg h.val.2 hPack.symm).trans hDeckPacked
    rw [hDeckValue]
    simp only [ContinuousLinearEquiv.symm_apply_apply, moveTensor_apply,
      ContinuousLinearEquiv.coe_coe]
    exact congrArg (fun w => C.isotropy k (P w))
      (funext fun j => h.val.1.symm_apply_apply (a j))
  let _ : T2Space (Completion.Ambient disk) := G.ambientT2
  let _ : OpensMeasurableSpace M := BorelSpace.opensMeasurable
  have hΩOpen : IsOpen Ω := hΩ
  have hΩMeas : MeasurableSet Ω := hΩOpen.measurableSet
  have hTangent := same_original_normal_cover_tangent_equiv G ν S.metricData hGeom.metric s
  rw [← hGeom.atlasReduction.1 s] at hTangent
  choose tangent hTangentValue using hTangent
  let Fsupport (n : ℕ) := Φ '' tsupport (f n)
  have hFsupportComp (n : ℕ) : IsCompact (Fsupport n) := by
    have hΦ : ContinuousOn Φ U :=
      C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hz => hz)
    exact (hfCompact n).image_of_continuousOn (hΦ.mono ((hfB n).trans hBall))
  have hFsupportW (n : ℕ) : Fsupport n ⊆ Wphys := by
    rw [hW]
    exact image_mono (hfB n)
  have hFsupportU (n : ℕ) : Fsupport n ⊆ Φ '' U := image_mono ((hfB n).trans hBall)
  have hTDesc (n : ℕ) :=
    OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas.the_original_compact_deck_tensor_descends_with_its_literal_atlas_reads
      S hν hGeom s B hBall (f n) (hf n) (hfDeck n)
      (fun k => by obtain ⟨h, hk, _⟩ := hInteger k; exact ⟨h.val.1, hk⟩)
      (hfB n) tangent hTangentValue hSaturation (hFsupportComp n).isClosed
  choose Ts hTsZero hPointRead hOrb using hTDesc
  have hTsRead (n : ℕ) (z : U₀) : originalAxisTensorLift E C (Ts n) z = f n z.val := by
    ext1 a
    rw [originalAxisTensorLift_value]
    exact (hPointRead n z a).symm
  have hSmooth (n : ℕ) : CovariantSobolev.SmoothTensor A (Ts n) :=
    OriginalASDActualAxisTensorDescentHasNativeSmoothness.the_same_original_descended_axis_tensor_is_natively_smooth
      S hν hGeom s (f n) (hf n) (Fsupport n) (hFsupportComp n).isClosed
      (hFsupportU n) (Ts n) (hTsZero n) (hPointRead n)

  let NativeJet (n j : ℕ) := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref
    (Ts n) (hSmooth n) j
  let CoverJet (n j : ℕ) := originalCoverCovariantTensorJetFamily p (f n) D Γ j
  have hCoverJetRead (n j : ℕ) (z : U₀) (a : Fin (rank j) → Coord) :
      CoverJet n j z.val a = C.fiberIsometry z (NativeJet n j (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (a i))) :=
    (hSmoothJetRead p (Ts n) (hSmooth n) (f n) (hf n).contDiffOn
      (fun z a => congrArg (fun F : AxisTensor A p => F a) (hTsRead n z).symm)).2 j z a
  let JetLp (n k : ℕ) := assemblePackedL2 p k phys (fun w => Ja k w n)
  let TargetLp (k : ℕ) := assemblePackedL2 p k phys (L k)
  have hCoverConverges (k : ℕ) (hk : k ≤ m) :
      Tendsto (fun n => JetLp n k) atTop (𝓝 (TargetLp k)) :=
    (assemblePackedL2_continuous p k phys).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun w => (hJa k hk w).2)
  have hTargetRead (k : ℕ) (hk : k ≤ m) :
      (fun z => TargetLp k z) =ᵐ[phys] F' k := by
    have hAss := assemblePackedL2_ae p k phys (L k)
    filter_upwards [hAss,ae_all_iff.2 (fun w => hL k hk w)] with z hz hZ
    rw [show TargetLp k z = assemblePackedTail p k (fun w => L k w z) from hz]
    simp only [hZ,Rw,assemblePackedTail_apply]
  have hJetRead (n k : ℕ) (hk : k ≤ m) :
      (fun z => JetLp n k z) =ᵐ[phys] (fun z => CoverJet n k (c+z)) := by
    have hAss := assemblePackedL2_ae p k phys (fun w => Ja k w n)
    have hStored (w : Fin k → Fin 4) :
        (fun z => Ja k w n z) =ᵐ[phys]
          CovariantAxisRecursion.covDerivative
            (packedConnection p D' Γ') (christoffelCoefficients Γ') k (v n) w := by
      rw [CovariantAxisRecursion.covDerivative_eq_natRec]
      exact (hJa k hk w).1 n
    filter_upwards [hAss, ae_all_iff.2 hStored, hOff] with z hz hj hZ
    rw [show JetLp n k z = assemblePackedTail p k (fun w => Ja k w n z) from hz]
    have hh (w : Fin k → Fin 4) := packed_covDerivative_reads_shifted_family p c U
      C.uniformizing_open D Γ hConn.1 hΓ.contDiffOn (v n) (hApp n).1 k w z
        (hBc (Metric.ball_subset_closedBall hZ.2))
    have hRows : (fun w => Ja k w n z) =
        fun w => packedTail k w (CoverJet n k (c+z)) := by
      funext w
      exact (hj w).trans (hh w)
    rw [hRows, assemblePackedTail_apply]
  let read {k : ℕ} (P : ASDAdjoint.CovariantTensor E (rank k)) :=
    CovariantWeakSobolev.weightedTensor A g b (fun _ => 1) P
  have hReadCFC {k : ℕ} (P : ASDAdjoint.CovariantTensor E (rank k)) (x : M) :
      read P x = CFCMetricReadout.originalTensorReadout A g x b (P x) :=
    weighted_tensor_eq_CFC S P x
  have hReadJet (n k : ℕ) : CovariantSobolev.weightedJet A g Dref.val b (fun _ => 1) (Ts n) k =
      read (NativeJet n k) := weighted_jet_is_smooth_tensor_readout S (Ts n) (hSmooth n) k
  have hJetZero (n k : ℕ) (x : M) (hx : x ∉ Ω) : read (NativeJet n k) x = 0 := by
    rw [← hReadJet]
    let O : Set M := (Subtype.val : M → Completion.Ambient disk) ⁻¹' (Fsupport n)ᶜ
    have hO : IsOpen O := (hFsupportComp n).isClosed.isOpen_compl.preimage continuous_subtype_val
    exact weighted_jets_zero_on_open g Dref.val b (Ts n) hO
      (fun y hy => hTsZero n y hy) k x (fun h => hx (hFsupportW n h))
  have hNativeMeas (n k : ℕ) : AEStronglyMeasurable (read (NativeJet n k)) μ :=
    native_weighted_tensor_aestronglyMeasurable S (fun a => (hFrames a).1)
      (fun a => (hFrames a).2.2.2) (NativeJet n k)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref (Ts n) (hSmooth n) k)
  have hNativeSupport (k : ℕ) (hk : k ≤ m) :
      ∀ᵐ x ∂μ, x ∉ Ω → read (Tn k) x = 0 := by
    filter_upwards [hSupport ⟨k,Nat.lt_succ_of_le hk⟩] with x hx hxo
    have hTzero : Tn k x = 0 := by
      rw [hTn k hk]
      exact hx (fun h => hxo (hKsmall h))
    rw [hReadCFC (Tn k) x, hTzero, map_zero]
  have hNorm (k : ℕ) :=
    same_original_raw_native_CFC_norm_le_cover_norm_on_compact S hGeom s (rank k) QB
      (isCompact_closedBall _ _)
  choose Mnorm hMnorm hNormVal using hNorm
  have hOn (z : Coord) (hz : z ∈ D₀) :
      q z = ASDAdjoint.coverPoint ν C.chart ⟨c+z,hz⟩ := dite_eq_left hz
  have hPhysicalBound (n k : ℕ) (hk : k ≤ m) :
      ∀ᵐ z ∂phys, ‖read (NativeJet n k) (q z)‖ ≤ ‖Mnorm k‖ * ‖JetLp n k z‖ := by
    filter_upwards [hOff,hJetRead n k hk] with z hz hj
    let z' : U₀ := ⟨c+z,hz.1⟩
    have hqz : q z = ASDAdjoint.coverPoint ν C.chart z' := hOn z hz.1
    have hEz : z'.val ∈ QB := Metric.ball_subset_closedBall ((translated_ball c radius z).mpr hz.2)
    rw [hj, hqz, hReadCFC (NativeJet n k), Real.norm_of_nonneg (hMnorm k).le]
    exact hNormVal k (NativeJet n k) (CoverJet n k) (hCoverJetRead n k) z' hEz
  have hNativeMem (n k : ℕ) (hk : k ≤ m) : MemLp (read (NativeJet n k)) 2 μ :=
    memLp_of_physical_window hΩMeas hq hMap (hNativeMeas n k)
      (Eventually.of_forall (hJetZero n k)) (Lp.memLp (JetLp n k)) (hPhysicalBound n k hk)
  have hPhysicalDiff (n k : ℕ) (hk : k ≤ m) :
      ∀ᵐ z ∂phys, ‖read (NativeJet n k) (q z) - read (Tn k) (q z)‖ ≤
        ‖Mnorm k‖ * ‖JetLp n k z - TargetLp k z‖ := by
    filter_upwards [hOff,hJetRead n k hk,hTargetRead k hk] with z hz hj ht
    let z' : U₀ := ⟨c+z,hz.1⟩
    have hqz : q z = ASDAdjoint.coverPoint ν C.chart z' := hOn z hz.1
    have hEz : z'.val ∈ QB := Metric.ball_subset_closedBall ((translated_ball c radius z).mpr hz.2)
    let Tdiff := NativeJet n k - Tn k
    let Fdiff := CoverJet n k - F k
    have hReadFdiff (w : U₀) (a : Fin (rank k) → Coord) :
        Fdiff w.val a = C.fiberIsometry w (Tdiff (ASDAdjoint.coverPoint ν C.chart w)
          (fun i => ASDAdjoint.coverTangent ν C.chart w (a i))) := by
      have hFRead : F k w.val a = C.fiberIsometry w
          (Tn k (ASDAdjoint.coverPoint ν C.chart w)
            (fun i => ASDAdjoint.coverTangent ν C.chart w (a i))) :=
        original_actual_off_axis_cover_tensor_full_value E J C (rank k) (Tn k) w a
      simp only [Fdiff, Tdiff, Pi.sub_apply, sub_apply, map_sub, hCoverJetRead n k]
      exact congrArg (fun y : A => C.fiberIsometry w
        (NativeJet n k (ASDAdjoint.coverPoint ν C.chart w)
          (fun i => ASDAdjoint.coverTangent ν C.chart w (a i))) - y) hFRead
    let x := ASDAdjoint.coverPoint ν C.chart z'
    have hReadSub : read (NativeJet n k) x - read (Tn k) x =
        CFCMetricReadout.originalTensorReadout A g x b (Tdiff x) := by
      rw [hReadCFC (NativeJet n k), hReadCFC (Tn k)]
      exact (map_sub (CFCMetricReadout.originalTensorReadout A g x b) _ _).symm
    have hTargetAt : TargetLp k z = F k z'.val := ht
    calc
      _ = ‖CFCMetricReadout.originalTensorReadout A g x b (Tdiff x)‖ := by
        rw [show q z = x from hqz, hReadSub]
      _ ≤ Mnorm k * ‖Fdiff z'.val‖ := hNormVal k Tdiff Fdiff hReadFdiff z' hEz
      _ = _ := by
        rw [hj, hTargetAt, Real.norm_of_nonneg (hMnorm k).le]
        rfl
  let vn (n : ℕ) : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p m :=
    ⟨⟨Ts n,hSmooth n,fun j => by rw [hReadJet]; exact hNativeMem n j.val j.isLt.le_pred⟩, hOrb n⟩
  refine ⟨vn,?_,?_,?_⟩
  · intro n x hx
    exact hTsZero n x (fun h => hx (hWlarge (hFsupportW n h)))
  · intro n j
    have hco := ((vn n).val.property.2 j).coeFn_toLp
    filter_upwards [hco] with x hx hOut
    change ((vn n).val.property.2 j).toLp _ x = 0
    rw [hx,hReadJet]
    exact hJetZero n j.val x (fun h => hOut (hWlarge h))
  · have hEach (j : Fin (m+1)) : Tendsto
        (fun n => (ASDDomains.jetMap E J S.atlas g μ Aref Dref p m (vn n)).ofLp j)
        atTop (𝓝 ((jet T).ofLp j)) := by
      let k := j.val
      have hk : k ≤ m := j.isLt.le_pred
      have hTarget : MemLp (read (Tn k)) 2 μ := by
        rw [hTn k hk]
        exact T.property.2.2 j
      have hCon := same_physical_class_converges hΩMeas hq hMap
        (fun n => read (NativeJet n k)) (read (Tn k)) (fun n => hNativeMem n k hk) hTarget
        (fun n => JetLp n k) (TargetLp k) (hCoverConverges k hk)
        (fun n => by
          filter_upwards [hNativeSupport k hk] with x hx hxo
          rw [hJetZero n k x hxo,hx hxo,sub_zero])
        (fun n => hPhysicalDiff n k hk)
      have hNativeClass (n : ℕ) :
          (ASDDomains.jetMap E J S.atlas g μ Aref Dref p m (vn n)).ofLp j =
            (hNativeMem n k hk).toLp (read (NativeJet n k)) := by
        change ((vn n).val.property.2 j).toLp _ = _
        exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (hReadJet n k)))
      have hWeakClass : (jet T).ofLp j = hTarget.toLp (read (Tn k)) := by
        change (T.property.2.2 j).toLp _ = _
        apply MemLp.toLp_congr
        exact Eventually.of_forall (fun x => by
          change CovariantWeakSobolev.weightedTensor A g b (fun _ => 1) (T.val j) x =
            CovariantWeakSobolev.weightedTensor A g b (fun _ => 1) (Tn k) x
          rw [hTn k hk])
      simpa only [hNativeClass, hWeakClass] using hCon
    have hPi : Tendsto (fun n =>
        (ASDDomains.jetMap E J S.atlas g μ Aref Dref p m (vn n)).ofLp)
        atTop (𝓝 (jet T).ofLp) := tendsto_pi_nhds.mpr hEach
    have hLimit := ((PiLp.continuous_toLp 2 _).tendsto (jet T).ofLp).comp hPi
    change Tendsto (fun n => WithLp.toLp 2
        (ASDDomains.jetMap E J S.atlas g μ Aref Dref p m (vn n)).ofLp)
        atTop (𝓝 (WithLp.toLp 2 (jet T).ofLp)) at hLimit
    simpa only [WithLp.toLp_ofLp] using hLimit

end OrderedAxisJets

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactAxisWeakAdjointJetsHaveTheirActualOrbifoldCore
