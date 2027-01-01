import KnotHolonomy.ContractRevision20261029.ActualRegularBandDecay
import KnotHolonomy.ContractRevision20261029.ActualRegularConnectionNormalPullback

/-! The actual band Linfinity bound controls every value of the SAME
continuous normal-cover connection, INCLUDING its axis. A genuine
full-source scalar lift and the original metric-volume pullback are
used; no choice of values of an a.e. representative on the axis enters.
The tangent-vector factor is the original smooth covering metric. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualBandCoverEvaluation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarEnergy
open KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
open KnotHolonomy.ContractRevision20261021
open ActualSolutionCurvature OriginalCanonicalWeakFamily RegularWeightLogJetBounds
open KnotHolonomy.ContractRevision20261029.ActualContinuousConnection
open KnotHolonomy.ContractRevision20261029.ActualRegularConnectionNormalPullback
open KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCore
open KnotHolonomy.ContractRevision20261029.ActualRegularBandLinfty
open KnotHolonomy.ContractRevision20261029.ActualRegularBandDecay

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualBandCoverLog (s : Completion.Surface d) : Model 4 → ℝ :=
  (actualRegularWeight_log_orbifoldScalar S hphi s).choose

theorem actualBandCoverLog_contDiffOn (s : Completion.Surface d) :
    ContDiffOn ℝ ∞ (actualBandCoverLog S hphi s)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  (actualRegularWeight_log_orbifoldScalar S hphi s).choose_spec.1

theorem actualBandCoverLog_offAxis (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    actualBandCoverLog S hphi s z.val =
      Real.log (phi (coverPoint nu (S.atlas.charts s).chart z)) :=
  (actualRegularWeight_log_orbifoldScalar S hphi s).choose_spec.2.1 z

def actualBandCover (s : Completion.Surface d) (c : ℝ) (z : Model 4) : ℝ :=
  bandBump (max (delta false) (delta true)) (actualBandCoverLog S hphi s z+c)

theorem actualBandCover_contDiffOn (s : Completion.Surface d) (c : ℝ) :
    ContDiffOn ℝ ∞ (actualBandCover S hphi s c)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  (bandBump_contDiff _).comp_contDiffOn ((actualBandCoverLog_contDiffOn S hphi s).add contDiffOn_const)

theorem actualBandCover_offAxis (s : Completion.Surface d) (c : ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    actualBandCover S hphi s c z.val =
      actualRegularBand S (phi := phi) (max (delta false) (delta true)) c
        (coverPoint nu (S.atlas.charts s).chart z) := by
  unfold actualBandCover actualRegularBand
  rw [actualBandCoverLog_offAxis]

/-- This is a numerical norm of the SAME unweighted zero-jet class. -/
def actualBandConfigurationSize
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) (c : ℝ) : ℝ :=
  (eLpNorm (fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
    (a.val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) q) ⊤ S.measure).toReal

theorem actualBandConfigurationSize_nonneg
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) (c : ℝ) :
    0 ≤ actualBandConfigurationSize S (delta := delta) (phi := phi) a c := ENNReal.toReal_nonneg

include hS hphi in
theorem actualBandConfigurationSize_tendsto_zero
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    Tendsto (actualBandConfigurationSize S (delta := delta) (phi := phi) a)
      atTop (𝓝 0) := by
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (actualBand_configuration_Linfty_tendsto_zero S hS hphi a)

include hS hphi in
theorem actualBandConfiguration_top_ne_top
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (c : ℝ) (hc : actualBandStart S hS hphi ≤ c) :
    eLpNorm (fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
      (a.val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) q) ⊤ S.measure ≠ ⊤ := by
  obtain ⟨C,hC,hbound⟩ := actualBand_sobolev_Linfty_bound S hS hphi 1 (S.order-1)
    (by have := hS.order_admissible; omega)
  apply ne_of_lt ((hbound c hc a).trans_lt _)
  apply ENNReal.mul_lt_top hC
  apply ENNReal.sum_lt_top.mpr
  exact fun i _ => ((Lp.memLp (a.val i)).restrict _).eLpNorm_lt_top

include hS hphi in
/-- Only a scalar norm is transferred to the original intrinsic
coordinates; the vector-valued coefficient carrier stays E21. -/
theorem actualBand_regularConnection_norm_ae
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (c : ℝ) (hc : actualBandStart S hS hphi ≤ c) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ᵐ q ∂S.measure,
      ‖actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q‖ *
      ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (actualRegularConnection S hS a) q‖ ≤
      actualBandConfigurationSize S (delta := delta) (phi := phi) a c := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let f := fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
    (a.val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) q
  have hf : ∀ᵐ q ∂S.measure, ‖f q‖ₑ ≤ eLpNorm f ⊤ S.measure :=
    (enorm_ae_le_eLpNormEssSup f S.measure).mono fun q hq =>
      hq.trans eLpNormEssSup_le_eLpNorm_top
  have hnt : eLpNorm f ⊤ S.measure ≠ ⊤ := actualBandConfiguration_top_ne_top S hS hphi a c hc
  filter_upwards [actualRegularConnection_ae S hS a,hf] with q hqa hqf
  have heq : ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) (actualRegularConnection S hS a) q‖ =
      ‖(a.val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) q‖ := by
    rw [← KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]
    have hcanonical := congrArg norm (congrFun
      (originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
        1 (S.order-1) a (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) q)
    apply Eq.trans _ hcanonical
    congr 1
    unfold KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
    rw [hqa]
    rfl
  rw [heq]
  have hb := (ENNReal.toReal_le_toReal (by finiteness) hnt).mpr hqf
  simpa only [f,actualBandConfigurationSize,toReal_enorm,norm_smul] using hb

include hS hphi in
/-- Every point of the full original normal cover, including its axis,
receives the same actual physical bound. The displayed metric factor is
the original full-cover metric evaluated on the given tangent vector. -/
theorem actualBand_cover_evaluation_bound
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (s : Completion.Surface d) (c : ℝ) (hc : actualBandStart S hS hphi ≤ c)
    (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (v : Model 4) :
    ‖actualBandCover S hphi s c z •
      actualConnectionCoverContinuousTensor S hS s a z (fun _ : Fin 1 => v)‖ ≤
      (4 * Real.sqrt (actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z v v)) *
        actualBandConfigurationSize S (delta := delta) (phi := phi) a c := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let F := fun y => ‖actualBandCover S hphi s c y •
    actualConnectionCoverContinuousTensor S hS s a y (fun _ : Fin 1 => v)‖
  let G := fun y => (4 * Real.sqrt (actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) y v v)) *
    actualBandConfigurationSize S (delta := delta) (phi := phi) a c
  have hF : ContinuousOn F U :=
    ((actualBandCover_contDiffOn S hphi s c).continuousOn.smul
      ((actualCoverTensorEvaluation (fun _ : Fin 1 => v)).continuous.comp_continuousOn
        (actualConnectionCoverContinuousTensor_continuousOn S hS s a))).norm
  have hG : ContinuousOn G U := by
    have hm : Continuous (fun y => actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) y v v) :=
      (((actualCoverMetricTensor_contDiff nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s)).continuous).clm_apply
        continuous_const).clm_apply continuous_const
    exact ((continuous_const.mul (Real.continuous_sqrt.comp hm)).mul continuous_const).continuousOn
  obtain ⟨r,hr,hPr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).mem_nhds hz)
  let P := Metric.closedBall z r
  have hpull := nativeNormalCover_ae_compact S hS
    (nativeOriginalComplementAnchor S.completion) s P (isCompact_closedBall z r) hPr
    _ (actualBand_regularConnection_norm_ae S hS hphi a c hc)
  have hAE : ∀ᵐ y ∂volume.restrict P, F y ≤ G y := by
    filter_upwards [hpull] with y hy
    obtain ⟨hyoff,hybound⟩ := hy
    let yy : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨y,hyoff⟩
    have heval := actualTensor_evaluation_norm_le AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (actualRegularConnection S hS a) (coverPoint nu (S.atlas.charts s).chart yy)
      (fun _ : Fin 1 => coverTangent nu (S.atlas.charts s).chart yy v)
    have heval' : ‖actualConnectionCoverContinuousTensor S hS s a y (fun _ : Fin 1 => v)‖ ≤
        (4 * Real.sqrt (actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) y v v)) *
        ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
          AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (actualRegularConnection S hS a)
          (coverPoint nu (S.atlas.charts s).chart yy)‖ := by
      rw [actualConnectionCover_eq_regularPullback S hS a s yy,LinearIsometryEquiv.norm_map]
      simpa only [actualAtlasCover_metric S hS,Fin.prod_univ_one,Finset.sum_const,
        Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_one,nsmul_eq_mul,
        Nat.cast_ofNat] using heval
    dsimp only [F,G]
    rw [norm_smul,actualBandCover_offAxis S hphi s c yy]
    calc
      _ ≤ ‖actualRegularBand S (phi := phi) (max (delta false) (delta true)) c
          (coverPoint nu (S.atlas.charts s).chart yy)‖ *
          ((4 * Real.sqrt (actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) y v v)) *
          ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
            AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
            (fun _ => 1) (actualRegularConnection S hS a)
            (coverPoint nu (S.atlas.charts s).chart yy)‖) :=
        mul_le_mul_of_nonneg_left heval' (norm_nonneg _)
      _ = (4 * Real.sqrt (actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) y v v)) *
          (‖actualRegularBand S (phi := phi) (max (delta false) (delta true)) c
            (coverPoint nu (S.atlas.charts s).chart yy)‖ *
          ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
            AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
            (fun _ => 1) (actualRegularConnection S hS a)
            (coverPoint nu (S.atlas.charts s).chart yy)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hybound (by positivity)
  have hB : Metric.ball z r ⊆ U := Metric.ball_subset_closedBall.trans hPr
  have hmax : (fun y => max (F y) (G y)) =ᵐ[volume.restrict (Metric.ball z r)] G := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall hAE]
      with y hy
    exact max_eq_right hy
  have hh := Measure.eqOn_open_of_ae_eq hmax Metric.isOpen_ball
    (continuous_max.comp_continuousOn ((hF.mono hB).prodMk (hG.mono hB)))
    (hG.mono hB) (Metric.mem_ball_self hr)
  exact max_eq_right_iff.mp hh

#print axioms actualBand_regularConnection_norm_ae
#print axioms actualBand_cover_evaluation_bound

end KnotHolonomy.ContractRevision20261029.ActualBandCoverEvaluation
end
