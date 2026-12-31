import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead (anchoredHomRead)
open OriginalASDRegularSourcePRO002RealizationDifferentialRows (NativeCoordinate)
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead (BodyValue)
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
open PhysicalTangentMetric ChartSmoothMetricFrame AdjointTensorChartReadout

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMetricReadDetectsTheActualRankOneLimitAtEveryOrdinaryPoint

universe u

-- Pull a test vector back to the physical tangent space.  On the physical
-- orthonormal basis its return to the chart is precisely frameCoeff.
private theorem metric_coefficients_determine_hom
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] (g : SmoothMetric (n := 4) M)
    (a : M) (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target)
    (X Y : BodyHom)
    (h : ∀ i, X (frameCoeff g a z i) = Y (frameCoeff g a z i)) :
    X = Y := by
  let χ := extChartAt (𝓡 4) a
  let q := χ.symm z
  let τ := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have hq : q ∈ τ.baseSet := by
    simpa only [τ, q, χ, TangentBundle.trivializationAt_baseSet, extChartAt_source]
      using χ.map_target hz
  let e := PhysicalTangent.toNative g q
  let R : PhysicalTangent g q →ₗ[ℝ] Model 4 :=
    (τ.continuousLinearMapAt ℝ q).toLinearMap.comp e.toLinearMap
  have hR (v : Model 4) : R (e.symm (τ.symmL ℝ q v)) = v := by
    change τ.continuousLinearMapAt ℝ q (e (e.symm (τ.symmL ℝ q v))) = v
    rw [e.apply_symm_apply]
    exact τ.continuousLinearMapAt_symmL (R := ℝ) hq v
  obtain ⟨b, hb⟩ := physicalFrame_basis_exists g a z hz
  have hframe (i : Fin 4) : R (b i) = frameCoeff g a z i := by
    rw [hb i, physicalFrame, same_metric_frame_is_its_anchored_tangent_return g a z hz i]
    exact hR _
  have he : X.toLinearMap.comp R = Y.toLinearMap.comp R := by
    apply b.toBasis.ext
    intro i
    change X (R (b i)) = Y (R (b i))
    rw [hframe i]
    exact h i
  apply ContinuousLinearMap.ext
  intro v
  let w := e.symm (τ.symmL ℝ q v)
  have hw : X (R w) = Y (R w) := DFunLike.congr_fun he w
  have hv : R w = v := hR v
  rwa [hv] at hw

-- In rank one, a constant index Fin 1 → Fin 4 selects any desired column.
private theorem injective_at_target
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) (z : Model 4) :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    z ∈ (extChartAt (𝓡 4) a).target → Injective (actualHomMetricRead G g a z) := by
  let _ := ASDGeometry.complementCharts G
  let _ := ASDGeometry.complementManifold G
  intro hz X Y h
  apply metric_coefficients_determine_hom g a z hz X Y
  intro i
  let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  apply b.repr.injective
  apply PiLp.ext
  intro j
  rw [b.repr_apply_apply, b.repr_apply_apply]
  conv_lhs => rw [real_inner_comm]
  conv_rhs => rw [real_inner_comm]
  exact congrArg (fun v : ActualHomMetricCoordinates => v.ofLp (fun _ => i, j)) h

-- The closed inequality is encoded by equality with its truncation.  Only
-- the approximant and the proposed representative must be continuous.
private theorem bound_on_open_ball
    {s : ℝ} (d : Model 4 → ℝ) (r : ℝ)
    (hd : ContinuousOn d (Metric.ball 0 s))
    (ha : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : Model 4) s), d z ≤ r) :
    ∀ z ∈ Metric.ball (0 : Model 4) s, d z ≤ r := by
  let U := Metric.ball (0 : Model 4) s
  have hu : IsOpen U := Metric.isOpen_ball
  have he : (fun x => min (d x) r) =ᵐ[volume.restrict U] d := by
    filter_upwards [ha] with x hx
    exact min_eq_left hx
  have hc : ContinuousOn (fun x => min (d x) r) U :=
    hd.inf (continuousOn_const (c := r))
  intro z hz
  have hz' : min (d z) r = d z := Measure.eqOn_open_of_ae_eq he hu hc hd hz
  exact hz'.symm.le.trans (min_le_right _ _)

private theorem same_limit_on_ball
    {F : Type*} [NormedAddCommGroup F] (s : ℝ)
    (L : ℕ → Model 4 → F) (X Y : Model 4 → F)
    (hL : ∀ i, ContinuousOn (L i) (Metric.ball 0 s))
    (hY : ContinuousOn Y (Metric.ball 0 s))
    (he : Y =ᵐ[volume.restrict (Metric.ball 0 s)] X)
    (hX : ∀ i, ∀ z ∈ Metric.ball (0 : Model 4) s,
      ‖L i z - X z‖ ≤ 1 / ((i : ℝ) + 1)) :
    EqOn X Y (Metric.ball 0 s) := by
  let U := Metric.ball (0 : Model 4) s
  let ε := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound (i : ℕ) : ∀ z ∈ U, ‖L i z - Y z‖ ≤ ε i := by
    apply bound_on_open_ball (s := s) (fun z => ‖L i z - Y z‖) (ε i)
    · exact ((hL i).sub hY).norm
    · filter_upwards [he, ae_restrict_mem (show MeasurableSet U from
        Metric.isOpen_ball.measurableSet)] with z hz hu
      rw [hz]
      exact hX i z hu
  intro z hz
  have hdist (i : ℕ) : dist (X z) (Y z) ≤ ε i + ε i := by
    refine (dist_triangle _ (L i z) _).trans (add_le_add ?_ ?_)
    · rw [dist_comm, dist_eq_norm]
      exact hX i z hz
    · rw [dist_eq_norm]
      exact hbound i z hz
  have hzero : dist (X z) (Y z) ≤ (0 : ℝ) + 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hε.add hε) (Eventually.of_forall hdist)
  rw [add_zero] at hzero
  exact dist_eq_zero.mp (le_antisymm hzero dist_nonneg)

-- A subtraction is performed before switching from the anchored chart
-- to the native point read.  The two bases need not be identical.
private theorem local_difference_norm
    {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a : ASDGeometry.Complement G) (B H : ASDAdjoint.CovariantTensor E 1)
      (z : Model 4), z ∈ chartDomain E J a →
    let q := (extChartAt (𝓡 4) a).symm z
    let L := localReadout E J (p := 1) g a (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)
    let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
      ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
    ‖L B z - L H z‖ = ‖R (B q) - R (H q)‖ := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro a B H z hz q L R
  have hl : L (B - H) z = L B z - L H z := by
    rw [map_sub]
    rfl
  have hr : R ((B - H) q) = R (B q) - R (H q) := by
    exact map_sub R (B q) (H q)
  rw [← hl, ← hr]
  exact localReadout_norm_oldCFC E J g a (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)
    ASDDomains.coefficientBasis (B - H) z hz

private theorem continuous_matrix_action
    {F D : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (R : Model 4 → F →L[ℝ] D) (θ : Model 4 → Model 4)
    (f : Model 4 → F) (U W : Set (Model 4))
    (hR : ContDiffOn ℝ ∞ R W) (hθ : Continuous θ) (hmap : MapsTo θ U W)
    (hf : ContinuousOn f U) :
    ContinuousOn (fun z => R (θ z) (f z)) U :=
  (hR.continuousOn.comp hθ.continuousOn hmap).clm_apply hf

theorem the_metric_read_detects_the_actual_rank_one_limit_at_every_ordinary_point :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let _μ := S.measure
    let g := S.metricData.metric
    let _A₀ := S.reference.val.val
    let _D₀ := S.nativeAdjoint
    ∀ H : ASDAdjoint.CovariantTensor E 1,
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
    let ε := fun i : ℕ => 1 / ((i : ℝ) + 1)
    ∀ B : ℕ → ASDAdjoint.CovariantTensor E 1,
    (∀ i, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (B i)) →
    (∀ i q, ‖C (B i) q - C H q‖ ≤ ε i) →
    ∀ a : P,
    let χ := extChartAt (𝓡 4) a
    let θ := fun z : Model 4 => χ a + z
    let A := fun z => anchoredHomRead ASDAdjoint.AdjointModel a H (θ z)
    ∀ s : ℝ,
    let V := Metric.ball (0 : Model 4) s
    V ⊆ θ ⁻¹' (AdjointTensorChartReadout.chartDomain E J a) →
    ∀ f : Model 4 → BodyValue, ContinuousOn f V →
    (f =ᵐ[volume.restrict V] fun z => bodyHomRead (A z)) →
    ∀ z ∈ V, A z = bodyHomReturn (f z) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro _μ g _A₀ _D₀ H C ε B hB hlim a χ θ A s V hV f hf hae
  let U := chartDomain E J a
  let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let L := localReadout E J (p := 1) g a b
  let R := actualHomMetricRead G g a
  let X := fun z => L H (θ z)
  let Y := fun z => R (θ z) (bodyHomReturn (f z))
  let F := fun (i : ℕ) (z : Model 4) => L (B i) (θ z)
  have hθ : Continuous θ := continuous_const.add continuous_id
  have hU : MapsTo θ V U := hV
  have ht : MapsTo θ V χ.target := fun _ hz => (hU hz).1
  have hF (i : ℕ) : ContinuousOn (F i) V := by
    have hc : ContinuousOn (L (B i)) U :=
      (localReadout_smooth E J g a b (B i) (hB i)).continuousOn
    exact hc.comp hθ.continuousOn hU
  have hY : ContinuousOn Y V := by
    have hret : ContinuousOn (fun z => bodyHomReturn (f z)) V :=
      bodyHomReturn.continuous.comp_continuousOn hf
    exact continuous_matrix_action (F := BodyHom) (D := ActualHomMetricCoordinates)
      R θ (fun z => bodyHomReturn (f z)) V χ.target
      (actualHomMetricRead_smooth G g a) hθ ht hret
  have hread (z : Model 4) (hz : z ∈ V) : X z = R (θ z) (A z) :=
    same_original_rank_one_metric_read_has_its_actual_hom_formula G E J g a H (θ z) (hU hz)
  have he : Y =ᵐ[volume.restrict V] X := by
    have hm : MeasurableSet V := Metric.isOpen_ball.measurableSet
    filter_upwards [hae, ae_restrict_mem hm] with z hez hz
    change f z = bodyHomRead (A z) at hez
    change R (θ z) (bodyHomReturn (f z)) = X z
    rw [hez, same_body_hom_return_recovers_the_whole_rank_one_map, hread z hz]
  have hX (i : ℕ) (z : Model 4) (hz : z ∈ V) : ‖F i z - X z‖ ≤ ε i := by
    let q := χ.symm (θ z)
    calc
      ‖F i z - X z‖ = ‖C (B i) q - C H q‖ :=
        local_difference_norm E J g a (B i) H (θ z) (hU hz)
      _ ≤ ε i := hlim i q
  have hsame : EqOn X Y V := same_limit_on_ball s F X Y hF hY he hX
  intro z hz
  apply injective_at_target G g a (θ z) (ht hz)
  exact (hread z hz).symm.trans (hsame hz)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let _μ := S.measure
    let g := S.metricData.metric
    let _A₀ := S.reference.val.val
    let _D₀ := S.nativeAdjoint
    ∀ H : ASDAdjoint.CovariantTensor E 1,
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
    let ε := fun i : ℕ => 1 / ((i : ℝ) + 1)
    ∀ B : ℕ → ASDAdjoint.CovariantTensor E 1,
    (∀ i, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (B i)) →
    (∀ i q, ‖C (B i) q - C H q‖ ≤ ε i) →
    ∀ a : P,
    let χ := extChartAt (𝓡 4) a
    let θ := fun z : Model 4 => χ a + z
    let A := fun z => anchoredHomRead ASDAdjoint.AdjointModel a H (θ z)
    ∀ s : ℝ,
    let V := Metric.ball (0 : Model 4) s
    V ⊆ θ ⁻¹' (AdjointTensorChartReadout.chartDomain E J a) →
    ∀ f : Model 4 → BodyValue, ContinuousOn f V →
    (f =ᵐ[volume.restrict V] fun z => bodyHomRead (A z)) →
    ∀ z ∈ V, A z = bodyHomReturn (f z) := the_metric_read_detects_the_actual_rank_one_limit_at_every_ordinary_point.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheMetricReadDetectsTheActualRankOneLimitAtEveryOrdinaryPoint
