import KnotHolonomy.ProofExecution20261113.OriginalOrientedCoverReadsTheActualSelfDualPartInEveryPositiveLinearFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineOrientation
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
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
open OriginalOrientedCoverReadsTheActualSelfDualPartInEveryPositiveLinearFrame
open OriginalASDRegularSourcePRO002OrdinaryAffineOrientation
set_option maxHeartbeats 82000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 1400000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualOrientationReadsThePhysicalProjectionEverywhereOnBothKindsOfWindows

universe u

open KnotHolonomy.Dots.Development
open SphereIntegration hiding E4
open SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open private axis coordinate_sum bilinear_slots evaluated_top_form_basis_det
    physical_volume_coefficient_in_actual_axes native_ambient_inclusion_orientation_ne_zero
    hodge_in_physical_axes from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

private theorem continuous_density_sign_on_closed_ball (c : Model 4) (R : ℝ) (hR : 0 < R)
    (D : Model 4 → ℝ) (hc : ContinuousOn D (Metric.closedBall c R))
    (hn : ∀ x ∈ Metric.closedBall c R, D x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ Metric.closedBall c R,
      (if 0 < D x then (1 : ℝ) else -1) = σ := by
  have hconn := (convex_closedBall c R).isPreconnected
  have hcenter : c ∈ Metric.closedBall c R := Metric.mem_closedBall_self hR.le
  have hsep (x y : Model 4) (hx : x ∈ Metric.closedBall c R)
      (hy : y ∈ Metric.closedBall c R) (hx' : D x ≤ 0) (hy' : 0 ≤ D y) : False := by
    obtain ⟨z, hz, he⟩ := hconn.intermediate_value hx hy hc (show (0:ℝ) ∈ Icc (D x) (D y) from ⟨hx',hy'⟩)
    exact hn z hz he
  refine ⟨if 0 < D c then 1 else -1, by split <;> simp, ?_⟩
  intro x hx
  have he : 0 < D x ↔ 0 < D c := by
    constructor
    · intro hp
      by_contra hq
      exact hsep c x hcenter hx (le_of_not_gt hq) hp.le
    · intro hq
      by_contra hp
      exact hsep x c hx hcenter (le_of_not_gt hp) hq.le
  simp only [he]

private theorem signed_projection_algebra
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (x y : F) :
    ε • ((1 / 2 : ℝ) • (x + y)) + ((1 - ε) / 2) • x =
      (1 / 2 : ℝ) • (x + ε • y) := by
  rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    add_right_comm, ← add_smul]
  rw [show ε * (1 / 2) + (1 - ε) / 2 = 1 / 2 by ring, mul_comm ε]

private theorem signed_density_after_change
    (σ d r t x y : ℝ) (hσ : σ = 1 ∨ σ = -1) (hd : d ≠ 0)
    (hr : 0 < r) (ht : 0 < t) (hx : x = σ * d * r)
    (hy : x = (if 0 < y then (1:ℝ) else -1) * t) :
    x = (if 0 < σ * d then (1:ℝ) else -1) * t := by
  have hn : σ * d ≠ 0 := mul_ne_zero (by rcases hσ with h|h <;> rw [h] <;> norm_num) hd
  rcases lt_or_gt_of_ne hn with h | h
  · rw [ite_eq_right (not_lt.mpr h.le)]
    have hx' : x < 0 := hx.trans_lt (mul_neg_of_neg_of_pos h hr)
    split_ifs at hy
    · linarith
    · exact hy
  · rw [ite_eq_left h]
    have hx' : 0 < x := by rw [hx]; exact mul_pos h hr
    split_ifs at hy
    · exact hy
    · linarith

private theorem common_physical_axes
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q)
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F)
      (L : Model 4 ≃L[ℝ] Model 4) (σ : ℝ),
      let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
      let v := fun i => e (axis i)
      let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v i) (v j)
      let v' := fun i => (L.trans e) (axis i)
      let ε : ℝ := if 0 < σ * P.det then 1 else -1
      A.PosDef → (σ = 1 ∨ σ = -1) → P.det ≠ 0 →
      (if 0 < ASDGeometry.orientationForm G q v then (1:ℝ) else -1) = σ →
      (∀ i : Fin 4, v' i = ∑ a : Fin 4, P a i • v a) ∧
      ∀ l : Fin 6,
        ASDGeometry.hodgeAt G g q T ![v' (ASDGeometry.pairFirst l),v' (ASDGeometry.pairSecond l)] =
          ε • ∑ k : Fin 6,
            FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (Pᵀ * (A * P)) l k •
              T ![v' (ASDGeometry.pairFirst k),v' (ASDGeometry.pairSecond k)] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ e T L σ P v A v' ε hA hσ hP hsign
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
  have hOrient : ASDGeometry.volumeCoefficient G g q * M.det = σ * Real.sqrt A.det := by
    rw [← hsign]
    exact physical_volume_coefficient_in_actual_axes G g q e hA
      (native_ambient_inclusion_orientation_ne_zero G q)
  let e' := L.trans e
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
  have hPos : A'.PosDef := by
    rw [hGram]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (hA.conjTranspose_mul_mul_same (B := P) (Matrix.mulVec_injective_of_det_ne_zero hP))
  have hV : ASDGeometry.volumeCoefficient G g q * M'.det = σ * P.det * Real.sqrt A.det := by
    rw [hM, Matrix.det_mul, ← mul_assoc, hOrient, mul_right_comm]
  have hp := physical_volume_coefficient_in_actual_axes G g q e' hPos
    (native_ambient_inclusion_orientation_ne_zero G q)
  have hh : ASDGeometry.volumeCoefficient G g q * M'.det = ε * Real.sqrt A'.det :=
    signed_density_after_change σ P.det _ _ _ (ASDGeometry.orientationForm G q v') hσ hP
      (Real.sqrt_pos.mpr hA.det_pos) (Real.sqrt_pos.mpr hPos.det_pos) hV hp
  refine ⟨hv, ?_⟩
  intro l
  rw [← hGram]
  exact hodge_in_physical_axes G g q e' T hPos ε hh l

theorem each_fixed_linear_frame_has_one_true_projection_sign_for_all_fields_on_the_original_ordinary_or_axis_ball :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ hG : S.GeometryConditions,
    (∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let g := ASDGeometry.chartMetricGram G S.metricData.metric a
      let row := fun (H : ASDClosedGraph.TwoForm E) (z : Model 4) (i j : Fin 4) =>
        T.continuousLinearMapAt ℝ (χ.symm z) (H (χ.symm z) ![chartFrame a z i, chartFrame a z j])
      ∀ (R : ℝ), 0 < R → Metric.closedBall (χ a) R ⊆ U →
      ∀ L : Model 4 ≃L[ℝ] Model 4,
        let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
        P.det ≠ 0 → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ (H : ASDClosedGraph.TwoForm E) (z : Model 4), z ∈ Metric.closedBall (χ a) R →
          let gL := Pᵀ * (g z * P)
          let FL := fun (Y : ASDClosedGraph.TwoForm E) (i j : Fin 4) =>
            ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • row Y z a b
          ∀ l : Fin 6,
            ε • positiveProjectedPair gL (nativePairRead (FL H)) l +
              ((1 - ε) / 2) • nativePairRead (FL H) l =
            FL (ASDClosedGraph.selfDualPart E S.metricData.metric H)
              (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)) ∧
    (∀ (s : Completion.Surface disk) (c : E4) (R : ℝ),
      let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
      let g := CovariantSobolev.metricGram gC
      0 < R → Metric.closedBall c R ⊆
        ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      ∀ L : E4 ≃L[ℝ] E4,
        let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
        P.det ≠ 0 → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ (H : ASDClosedGraph.TwoForm E) (w : ↥(atCover S s)), w.val ∈ Metric.ball c R →
          let gL := Pᵀ * (g w.val * P)
          let FL := fun (T : ASDClosedGraph.TwoForm E) (i j : Fin 4) =>
            ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • actualOrdered S s T w a b
          ∀ l : Fin 6,
            ε • positiveProjectedPair gL (nativePairRead (FL H)) l +
              ((1 - ε) / 2) • nativePairRead (FL H) l =
            FL (ASDClosedGraph.selfDualPart E S.metricData.metric H)
              (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro hG
  let Base := ASDGeometry.Complement G
  constructor
  · intro anchor χ T U gram row R hR hball L P hP
    let t := trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor
    let dir := fun (q : Base) (i : Fin 4) => t.symmL ℝ q (axis i)
    let ρ := fun q : Base => ASDGeometry.orientationForm G q (dir q)
    let D := fun z => ρ (χ.symm z)
    have hc : ContinuousOn D (Metric.closedBall (χ anchor) R) := by
      have hρ : ContinuousOn ρ χ.source :=
        (same_fixed_anchored_coordinate_orientation_is_smooth G anchor
          (ContinuousLinearEquiv.refl ℝ (Model 4))).continuousOn
      exact hρ.comp ((continuousOn_extChartAt_symm anchor).mono
        (show Metric.closedBall (χ anchor) R ⊆ χ.target from fun _ hz => (hball hz).1))
          (fun _ hz => χ.map_target (hball hz).1)
    have hn : ∀ z ∈ Metric.closedBall (χ anchor) R, D z ≠ 0 := by
      intro z hz
      have hzχ : z ∈ χ.target := (hball hz).1
      let q := χ.symm z
      have hq : q ∈ (chartAt (Model 4) anchor).source := by
        simpa only [q, χ, extChartAt_source] using χ.map_target hzχ
      have hb : q ∈ t.baseSet := by simpa only [t,TangentBundle.trivializationAt_baseSet] using hq
      let C := t.continuousLinearEquivAt ℝ q hb
      let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map C.symm.toLinearEquiv
      have hbasis : (b : Fin 4 → TangentSpace (𝓡 4) q) = dir q := by
        funext i
        change C.symm (EuclideanSpace.basisFun (Fin 4) ℝ i) = t.symmL ℝ q (axis i)
        rw [EuclideanSpace.basisFun_apply]
        exact congrFun (t.symm_continuousLinearEquivAt_eq (R := ℝ) hb) _
      intro hz0
      apply native_ambient_inclusion_orientation_ne_zero G q
      rw [evaluated_top_form_basis_det b, hbasis]
      exact mul_eq_zero_of_left hz0 _
    obtain ⟨σ,hσ,hs⟩ := continuous_density_sign_on_closed_ball (χ anchor) R hR D hc hn
    let ε : ℝ := if 0 < σ * P.det then 1 else -1
    refine ⟨ε, by unfold ε; split <;> simp, ?_⟩
    intro H z hz gL FL
    have hzχ : z ∈ χ.target := (hball hz).1
    let q := χ.symm z
    have hq : q ∈ (chartAt (Model 4) anchor).source := by
      simpa only [q, χ, extChartAt_source] using χ.map_target hzχ
    have hb : q ∈ t.baseSet := by simpa only [t,TangentBundle.trivializationAt_baseSet] using hq
    let e := (t.continuousLinearEquivAt ℝ q hb).symm
    have hdir (i : Fin 4) : e (axis i) = dir q i :=
      congrFun (t.symm_continuousLinearEquivAt_eq (R := ℝ) hb) _
    have he (i : Fin 4) : e (axis i) = chartFrame anchor z i := by
      rw [hdir]
      have ht := TangentBundle.symmL_trivializationAt (I := 𝓡 4) hq
      rw [(𝓡 4).range_eq_univ, mfderivWithin_univ] at ht
      change t.symmL ℝ q (axis i) = _
      rw [ht]
      change mfderiv (𝓡 4) (𝓡 4) χ.symm (χ q) (axis i) = chartFrame anchor z i
      rw [χ.right_inv hzχ]
      simp only [chartFrame,axis,EuclideanSpace.basisFun_apply,χ]
      rfl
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
    let g := S.metricData.metric
    let f := T.continuousLinearMapAt ℝ q
    let v := fun i => e (axis i)
    let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v i) (v j)
    have hAg : A = gram z := by
      funext i j
      change g.tensor q (e (axis i)) (e (axis j)) = _
      rw [he,he]; rfl
    have hA : A.PosDef := by
      rw [hAg]
      exact ChartLeviCivita.chartMetric_posDef g anchor z hzχ
    have hsign : (if 0 < ASDGeometry.orientationForm G q v then (1:ℝ) else -1) = σ := by
      have hvdir : v = dir q := funext hdir
      rw [hvdir]
      exact hs z hz
    let v' := fun i => (L.trans e) (axis i)
    obtain ⟨hv, htAll⟩ := common_physical_axes G g q e (H q) L σ hA hσ hP hsign
    change ∀ i : Fin 4, v' i = ∑ a : Fin 4, P a i • v a at hv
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
      rw [he a, he b]; rfl
    intro l
    have ht := htAll l
    have hA' : Pᵀ * (A * P) = gL := by rw [hAg] <;> rfl
    rw [hA'] at ht
    change ASDGeometry.hodgeAt G g q (H q) ![a l,b l] = ε •
      ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gL l k •
        H q ![a k,b k] at ht
    unfold positiveProjectedPair nativePairRead
    simp only [hslot]
    change ε • ((1 / 2 : ℝ) • (f (H q ![a l,b l]) + _)) + ((1 - ε) / 2) • f (H q ![a l,b l]) =
      f ((1 / 2 : ℝ) • (H q ![a l,b l] + ASDGeometry.hodgeAt G g q (H q) ![a l,b l]))
    rw [ht]
    simp only [map_smul,map_add,map_sum,a,b]
    exact signed_projection_algebra ε _ _
  · intro s c R gC gram hR hU L P hP
    obtain ⟨σ, hσ, hsigns, _⟩ :=
      the_same_original_oriented_cover_reads_the_actual_self_dual_part_in_all_positive_coordinates
        S hG s c R hR hU
    let ε : ℝ := if 0 < σ * P.det then 1 else -1
    refine ⟨ε, by unfold ε; split <;> simp, ?_⟩
    intro H w hw gL FL
    have hs := hsigns w hw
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
    let v' := fun i => (L.trans e) (axis i)
    obtain ⟨hv, htAll⟩ := common_physical_axes G g q e (H q) L σ hA hσ hP hsign
    change ∀ i : Fin 4, v' i = ∑ a : Fin 4, P a i • v a at hv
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
    have ht := htAll l
    have hA' : Pᵀ * (A * P) = gL := by rw [hAg] <;> rfl
    rw [hA'] at ht
    change ASDGeometry.hodgeAt G g q (H q) ![a l,b l] = ε •
      ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient gL l k •
        H q ![a k,b k] at ht
    unfold positiveProjectedPair nativePairRead
    simp only [hslot]
    change ε • ((1 / 2 : ℝ) • (f (H q ![a l,b l]) + _)) + ((1 - ε) / 2) • f (H q ![a l,b l]) =
      f ((1 / 2 : ℝ) • (H q ![a l,b l] + ASDGeometry.hodgeAt G g q (H q) ![a l,b l]))
    rw [ht]
    simp only [map_smul,map_add,map_sum,a,b]
    exact signed_projection_algebra ε _ _

end KnotHolonomy.ProofExecution20261113.OriginalOneActualOrientationReadsThePhysicalProjectionEverywhereOnBothKindsOfWindows
