import KnotHolonomy.ProofExecution20261113.OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalOrientedCoverReadsTheActualSelfDualPartInEveryPositiveLinearFrame

universe u

open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open private single_orientation from
  KnotHolonomy.ProofExecution20261113.OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection
open private axis coordinate_sum bilinear_slots physical_volume_coefficient_in_actual_axes
    native_ambient_inclusion_orientation_ne_zero hodge_in_physical_axes from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

theorem the_same_original_oriented_cover_reads_the_actual_self_dual_part_in_all_positive_coordinates :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (c : Model 4) (R : ℝ),
      let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
      let g := CovariantSobolev.metricGram gC
      0 < R → Metric.closedBall c R ⊆
        ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (∀ w : ↥(atCover S s), w.val ∈ Metric.ball c R → coverSign S s w = σ) ∧
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (H : ASDClosedGraph.TwoForm S.bundle)
          (w : ↥(atCover S s)),
          let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
          let gL := Pᵀ * (g w.val * P)
          let FL := fun (T : ASDClosedGraph.TwoForm S.bundle) (i j : Fin 4) =>
            ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • actualOrdered S s T w a b
          0 < σ * P.det → w.val ∈ Metric.ball c R →
          ∀ l : Fin 6, positiveProjectedPair gL (nativePairRead (FL H)) l =
            FL (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H)
             (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) := by
  intro Knot disk ν omega S hG s c R gC gram hR hU
  obtain ⟨σ, hσ, hsigns⟩ := single_orientation S hG s c R hR hU
  refine ⟨σ, hσ, hsigns, ?_⟩
  intro L H w P gL FL hdet hw
  have hs := hsigns w hw
  classical
  let G := S.completion
  let Base := ASDGeometry.Complement G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : Base, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  let _ : ∀ q : Base, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  let _ : ∀ q : Base, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  let _ : ∀ q : Base, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  let _ : ∀ q : Base, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : Base, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : Base, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : Base, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : Base, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace Base := borel Base
  let _ : BorelSpace Base := ⟨rfl⟩
  let g := S.metricData.metric
  let C := S.atlas.charts s
  let q := ASDAdjoint.coverPoint ν C.chart w
  let f := C.fiberIsometry w
  have hTan := same_original_normal_cover_tangent_equiv G ν S.metricData hG.metric s
  rw [← hG.atlasReduction.1 s] at hTan
  obtain ⟨e,he⟩ := hTan w
  let v := fun i => e (axis i)
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v i) (v j)
  have hAg : A = gram w.val := by
    funext i j
    change g.tensor q (e (axis i)) (e (axis j)) = _
    rw [he,he,← show originalCoverMetricLinear gC w.val (axis i) (axis j) = gram w.val i j from
      congrFun (congrFun (cover_gram_is_metric_gram gC w.val) i) j]
    rw [original_cover_metric_linear_value]
    exact actual_raw_original_metric_is_same_bundled_cover_pullback S hG s w (axis i) (axis j)
  have hA : A.PosDef := hAg.symm ▸ CFCMetricReadout.metricGram_posDef gC w.val
  have hsign : (if 0 < ASDGeometry.orientationForm G q v then (1:ℝ) else -1) = σ := by
    simpa only [coverSign,v,he,C,q,G] using hs
  have hOrient : ASDGeometry.volumeCoefficient G g q * M.det = σ * Real.sqrt A.det := by
    rw [← hsign]
    exact physical_volume_coefficient_in_actual_axes G g q e hA
      (native_ambient_inclusion_orientation_ne_zero G q)
  let e' := L.trans e
  let v' := fun i => e' (axis i)
  let M' : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (ASDGeometry.tangentCoordinates G q (v' j)).ofLp i
  let A' : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v' i) (v' j)
  have hv (i : Fin 4) : v' i = ∑ a : Fin 4, P a i • v a := by
    calc
      v' i = e (L (axis i)) := rfl
      _ = e (∑ a : Fin 4, P a i • axis a) :=
        congrArg e (coordinate_sum (L (axis i))).symm
      _ = _ := by simp only [map_sum, map_smul, v]
  have hM : M' = M * P := by
    funext i j
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (ASDGeometry.tangentCoordinates G q (v' j)) = _
    rw [hv j, Matrix.mul_apply]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm (P a j) (M i a)
  have hGram : A' = Pᵀ * (A * P) := by
    funext i j
    change g.tensor q (v' i) (v' j) = _
    rw [hv i, hv j]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, A]
    first
    | apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
      done
    | rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
  have hA' : A' = gL := by rw [hGram, hAg]
  have hP : P.det ≠ 0 := fun heq => by rw [heq, mul_zero] at hdet; exact lt_irrefl _ hdet
  have hPos : A'.PosDef := by
    rw [hGram]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (hA.conjTranspose_mul_mul_same (B := P) (Matrix.mulVec_injective_of_det_ne_zero hP))
  have hV : 0 < ASDGeometry.volumeCoefficient G g q * M'.det := by
    rw [hM, Matrix.det_mul, ← mul_assoc, hOrient, mul_right_comm]
    exact mul_pos hdet (Real.sqrt_pos.mpr hA.det_pos)
  have hp := physical_volume_coefficient_in_actual_axes G g q e' hPos
    (native_ambient_inclusion_orientation_ne_zero G q)
  have hh : ASDGeometry.volumeCoefficient G g q * M'.det = 1 * Real.sqrt A'.det := by
    change ASDGeometry.volumeCoefficient G g q * M'.det =
      (if 0 < ASDGeometry.orientationForm G q v' then (1:ℝ) else -1) * Real.sqrt A'.det at hp
    split_ifs at hp
    · exact hp
    · linarith [Real.sqrt_nonneg A'.det]
  let a := fun i => v' (ASDGeometry.pairFirst i)
  let b := fun i => v' (ASDGeometry.pairSecond i)
  have hslot (B : ASDClosedGraph.TwoForm S.bundle) (i j : Fin 4) :
      FL B i j = f (B q ![v' i,v' j]) := by
    symm
    change f ((B q).toContinuousMultilinearMap ![v' i,v' j]) = _
    rw [hv i, hv j, bilinear_slots _ v (fun a => P a i) (fun a => P a j), map_sum]
    unfold FL
    apply Finset.sum_congr rfl
    intro a _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [map_smul]
    unfold v
    rw [he (axis a), he (axis b)]; rfl
  intro l
  have ht := hodge_in_physical_axes G g q e' (H q) hPos 1 hh l
  change ASDGeometry.hodgeAt G g q (H q) ![a l,b l] = (1 : ℝ) •
    ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A' l k •
      H q ![a k,b k] at ht
  rw [one_smul] at ht
  unfold positiveProjectedPair nativePairRead
  simp only [hslot,← hA']
  change (1 / 2 : ℝ) • (f (H q ![a l,b l]) + _) =
    f ((1 / 2 : ℝ) • (H q ![a l,b l] + ASDGeometry.hodgeAt G g q (H q) ![a l,b l]))
  rw [ht]
  simp only [map_smul,map_add,map_sum,a,b]

end KnotHolonomy.ProofExecution20261113.OriginalOrientedCoverReadsTheActualSelfDualPartInEveryPositiveLinearFrame
