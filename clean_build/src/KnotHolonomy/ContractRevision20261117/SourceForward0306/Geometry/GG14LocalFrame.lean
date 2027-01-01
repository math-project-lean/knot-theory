import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14NativeEndpoint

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
local instance localFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance localFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance localFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance localFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/- Both the actual ODE solution and its interval size are constructed from B.
The endpoint's smallness/domain hypotheses are discharged by its continuity
at the zero segment, not inserted as new SOURCE assumptions. -/
theorem actualEndpoint_local_ODE_and_invertible (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc (0 : ℝ) 1 ⊆ V) (hbox : U ×ˢ V ⊆ scaledCoordinateDomain S p k)
    {z : Model 4} (hz : (z,0) ∈ U)
    (R : ℝ) (hR : 0 < R)
    (hseg : ∀ t ∈ Icc (-R) R, (z,t) ∈ coordinateParameterDomain S p k) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt (fun r => scaledEndpoint S hS p k (z,r))
        (coordinateOperator S hS p k (z,t) (scaledEndpoint S hS p k (z,t))) t ∧
      Function.Bijective (scaledEndpoint S hS p k (z,t)) := by
  obtain ⟨δ,hδ,hδR,F,hF0,hF,hbij⟩ := coordinateTransport_local_exists S hS p k z R hR hseg
    (ContinuousLinearEquiv.refl ℝ AdjointModel)
  have hpath : Continuous (fun t : ℝ => (z,t)) := continuous_const.prodMk continuous_id
  have hdom : ∀ᶠ t in nhds (0 : ℝ), (z,t) ∈ U :=
    hpath.continuousAt.eventually (hU.mem_nhds hz)
  have hcont : ContinuousAt (fun t : ℝ => ‖scaledCoefficientProfile S hS p k (z,t)‖) 0 :=
    (((scaledCoefficientProfile_smoothOn S hS p k hU hV hI hbox).contDiffAt
      (hU.mem_nhds hz)).continuousAt.comp hpath.continuousAt).norm
  have hsmall0 : ‖scaledCoefficientProfile S hS p k (z,0)‖ < 1 := by
    rw [scaledCoefficientProfile_zero]; norm_num
  have hsmall : ∀ᶠ t in nhds (0 : ℝ), ‖scaledCoefficientProfile S hS p k (z,t)‖ < 1 :=
    hcont.eventually (Iio_mem_nhds hsmall0)
  obtain ⟨e,he,hesub⟩ := Metric.mem_nhds_iff.mp (hdom.and hsmall)
  let ε : ℝ := min δ e
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεe : ε ≤ e := min_le_right _ _
  have hε : 0 < ε := lt_min hδ he
  have heq : EqOn (fun t => scaledEndpoint S hS p k (z,t)) F (Ioo (-ε) ε) := by
    intro t ht
    have hte : t ∈ Metric.ball (0 : ℝ) e := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1,ht.2]
    have hn := hesub hte
    apply scaledEndpoint_eq_actual_curve S hS p k hI hbox hn.1 hn.2 F hF0
    intro s hs
    have hts : t*s ∈ Ioo (-δ) δ := by
      have htδ : -δ < t ∧ t < δ := by constructor <;> linarith [ht.1,ht.2]
      have ha : |t*s| ≤ |t| := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg t)).trans_eq (mul_one _)
      exact abs_lt.mp (ha.trans_lt (abs_lt.mpr htδ))
    exact (hF (t*s) (Ioo_subset_Icc_self hts)).hasDerivAt (Icc_mem_nhds hts.1 hts.2)
  refine ⟨ε,hε,hεδ.trans hδR,?_⟩
  intro t ht
  have htδ : t ∈ Ioo (-δ) δ := by constructor <;> linarith [ht.1,ht.2]
  have hd := (hF t (Ioo_subset_Icc_self htδ)).hasDerivAt (Icc_mem_nhds htδ.1 htδ.2)
  have hevent : (fun r => scaledEndpoint S hS p k (z,r)) =ᶠ[nhds t] F :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) (fun r hr => heq hr)
  have hpoint : scaledEndpoint S hS p k (z,t) = F t := heq ht
  refine ⟨?_,?_⟩
  · rw [hpoint]
    exact hd.congr_of_eventuallyEq hevent
  · rw [hpoint]
    exact hbij t (Ioo_subset_Icc_self htδ)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actualEndpoint_local_ODE_and_invertible
