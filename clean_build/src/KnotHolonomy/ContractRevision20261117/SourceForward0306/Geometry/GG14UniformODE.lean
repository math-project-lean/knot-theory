import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14ProfileBox

/- Actual original B binding of the fixed-interval smooth endpoint. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance uniformODEFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance uniformODEFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance uniformODEFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance uniformODEFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem uniformStage_parameter_mem (z b : Model 4) {r δ t : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hgeo : δ*nativeClockSize ≤ r/16)
    (hb : dist b z ≤ 2*δ*nativeClockSize) (ht : |t| ≤ 2*δ) :
    (b,t) ∈ uniformScaledBaseBox z r := by
  have hscale : δ ≤ δ*nativeClockSize := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left nativeClockSize_one_le hδ.le
  rw [uniformScaledBaseBox, Metric.mem_ball, Prod.dist_eq]
  apply max_lt_iff.mpr
  constructor
  · change dist b z < r/2
    linarith
  · change dist t 0 < r/2
    rw [Real.dist_eq,sub_zero]
    linarith

theorem uniformStage_parameter_compact (z b : Model 4) {r δ t : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hgeo : δ*nativeClockSize ≤ r/16)
    (hb : dist b z ≤ 2*δ*nativeClockSize) (ht : |t| ≤ 2*δ) :
    (b,t) ∈ Metric.closedBall (z,(0:ℝ)) r := by
  have h := Metric.mem_ball.mp (uniformStage_parameter_mem z b hr hδ hgeo hb ht)
  exact Metric.mem_closedBall.mpr (by linarith)

/- Internal uniform theorem. Its numeric and compact-bound arguments are all
produced by actual_uniform_clock_data in the final actual constructor. -/
theorem uniformEndpoint_ODE (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1) (k : Fin 4)
    (hK : Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k)
    (hM : ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ))
    (b : Model 4) (hb : dist b z ≤ 2*δ*nativeClockSize) :
    ∀ t ∈ Ioo (-2*δ) (2*δ),
      ContDiffAt ℝ ∞ (scaledEndpoint S hS p k) (b,t) ∧
      HasDerivAt (fun u => scaledEndpoint S hS p k (b,u))
        (coordinateOperator S hS p k (b,t) (scaledEndpoint S hS p k (b,t))) t ∧
      Function.Bijective (scaledEndpoint S hS p k (b,t)) := by
  have hseg : ∀ t ∈ Icc (-2*δ) (2*δ), (b,t) ∈ coordinateParameterDomain S p k := by
    intro t ht
    exact hK (uniformStage_parameter_compact z b hr hδ hgeo hb (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩))
  have hbound : ∀ t ∈ Icc (-2*δ) (2*δ), ‖coordinateOperator S hS p k (b,t)‖ ≤ (M:ℝ) := by
    intro t ht
    exact hM _ (uniformStage_parameter_compact z b hr hδ hgeo hb (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩))
  obtain ⟨F,hF0,hF,hbij⟩ := coordinateTransport_exists_invertible S hS p k b
    (⟨0,by constructor <;> linarith⟩ : Icc (-2*δ) (2*δ)) (by constructor <;> linarith)
    (ContinuousLinearEquiv.refl ℝ AdjointModel) 1 M hseg hbound (by simpa using hPic)
  have hI : Icc (0:ℝ) 1 ⊆ Ioo (-1:ℝ) 2 := by intro s hs; constructor <;> linarith [hs.1,hs.2]
  have hbox := uniformScaledBox_domain S p z hr k hK
  have hsmall (t : ℝ) (ht : |t| ≤ 2*δ) : ‖scaledCoefficientProfile S hS p k (b,t)‖ < 1 :=
    (uniformScaledProfile_bound S hS p z hr M k hK hM
      (uniformStage_parameter_mem z b hr hδ hgeo hb ht)).trans_lt
      ((mul_le_mul_of_nonneg_right ht M.property).trans_lt hVol)
  have heq : EqOn (fun t => scaledEndpoint S hS p k (b,t)) F (Ioo (-2*δ) (2*δ)) := by
    intro t ht
    have htAbs : |t| < 2*δ := abs_lt.mpr ⟨by linarith [ht.1],ht.2⟩
    apply scaledEndpoint_eq_actual_curve S hS p k hI hbox
      (uniformStage_parameter_mem z b hr hδ hgeo hb htAbs.le) (hsmall t htAbs.le) F hF0
    intro s hs
    have ha : |t*s| ≤ |t| := by
      rw [abs_mul,abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg t)).trans_eq (mul_one _)
    have hts : t*s ∈ Ioo (-2*δ) (2*δ) := by
      have hh := abs_lt.mp (ha.trans_lt htAbs)
      exact ⟨by linarith [hh.1],hh.2⟩
    exact (hF (t*s) (Ioo_subset_Icc_self hts)).hasDerivAt (Icc_mem_nhds hts.1 hts.2)
  intro t ht
  have htAbs : |t| < 2*δ := abs_lt.mpr ⟨by linarith [ht.1],ht.2⟩
  have hsmooth := scaledEndpoint_smoothAt S hS p k Metric.isOpen_ball isOpen_Ioo hI hbox
    (uniformStage_parameter_mem z b hr hδ hgeo hb htAbs.le) (hsmall t htAbs.le)
  have hpoint : scaledEndpoint S hS p k (b,t) = F t := heq ht
  have hevent : (fun u => scaledEndpoint S hS p k (b,u)) =ᶠ[nhds t] F :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) (fun u hu => heq hu)
  refine ⟨hsmooth,?_,?_⟩
  · rw [hpoint]
    exact ((hF t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq hevent
  · rw [hpoint]
    exact hbij t (Ioo_subset_Icc_self ht)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformStage_parameter_mem
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformEndpoint_ODE
