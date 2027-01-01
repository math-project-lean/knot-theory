import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14Reverse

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
local instance localReverseFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance localReverseFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance localReverseFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance localReverseFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/- The original coefficient supplies the actual forward solution; continuity
supplies a smaller interval for the actual translated reverse path. No curve,
inverse identity, or parameter-smoothness conclusion is an input. -/
set_option maxHeartbeats 300000 in
theorem actualEndpoint_local_reverse_identities (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc (0 : ℝ) 1 ⊆ V) (hbox : U ×ˢ V ⊆ scaledCoordinateDomain S p k)
    {z : Model 4} (hz : (z,0) ∈ U) (R : ℝ) (hR : 0 < R)
    (hseg : ∀ t ∈ Icc (-R) R, (z,t) ∈ coordinateParameterDomain S p k) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ t ∈ Ioo (-ε) ε,
      (scaledEndpoint S hS p k (coordinatePath z k t,-t)).comp
        (scaledEndpoint S hS p k (z,t)) = ContinuousLinearMap.id ℝ AdjointModel ∧
      (scaledEndpoint S hS p k (z,t)).comp
        (scaledEndpoint S hS p k (coordinatePath z k t,-t)) = ContinuousLinearMap.id ℝ AdjointModel := by
  obtain ⟨δ,hδ,hδR,hd⟩ := actualEndpoint_local_ODE_and_invertible S hS p k hU hV hI hbox hz R hR hseg
  have hp : Continuous (fun t : ℝ => (coordinatePath z k t,-t)) :=
    (((coordinatePath_smooth k).continuous.comp (continuous_const.prodMk continuous_id))).prodMk
      continuous_id.neg
  have hdom : ∀ᶠ t in nhds (0 : ℝ), (coordinatePath z k t,-t) ∈ U := by
    have hmem : U ∈ nhds (coordinatePath z k 0,-(0:ℝ)) := by
      simpa only [coordinatePath_zero, neg_zero] using hU.mem_nhds hz
    exact hp.continuousAt.eventually hmem
  have hA : ContinuousAt (scaledCoefficientProfile S hS p k) (coordinatePath z k 0,-(0:ℝ)) := by
    simpa only [coordinatePath_zero, neg_zero] using
      ((scaledCoefficientProfile_smoothOn S hS p k hU hV hI hbox).contDiffAt (hU.mem_nhds hz)).continuousAt
  have hn : ContinuousAt (fun t : ℝ => ‖scaledCoefficientProfile S hS p k (coordinatePath z k t,-t)‖) 0 :=
    by
      have hcomp : ContinuousAt (fun r : ℝ =>
          scaledCoefficientProfile S hS p k (coordinatePath z k r,-r)) 0 :=
        ContinuousAt.comp (f := fun r : ℝ => (coordinatePath z k r,-r))
          (x := 0) hA (hp.continuousAt (x := 0))
      exact hcomp.norm
  have hn0 : ‖scaledCoefficientProfile S hS p k (coordinatePath z k 0,-(0:ℝ))‖ < 1 := by
    rw [coordinatePath_zero, neg_zero, scaledCoefficientProfile_zero]; norm_num
  have hsmall : ∀ᶠ t in nhds (0 : ℝ),
      ‖scaledCoefficientProfile S hS p k (coordinatePath z k t,-t)‖ < 1 := hn.eventually (Iio_mem_nhds hn0)
  obtain ⟨e,he,hesub⟩ := Metric.mem_nhds_iff.mp (hdom.and hsmall)
  let ε : ℝ := min δ e
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεe : ε ≤ e := min_le_right _ _
  refine ⟨ε,lt_min hδ he,hεδ.trans hδR,?_⟩
  intro t ht
  have htδ : t ∈ Ioo (-δ) δ := by constructor <;> linarith [ht.1,ht.2]
  have hte : t ∈ Metric.ball (0 : ℝ) e := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hnbox := hesub hte
  let Q : AdjointModel ≃L[ℝ] AdjointModel :=
    (LinearEquiv.ofBijective (scaledEndpoint S hS p k (z,t)).toLinearMap (hd t htδ).2).toContinuousLinearEquiv
  have hQt : Q.toContinuousLinearMap = scaledEndpoint S hS p k (z,t) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hf : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => scaledEndpoint S hS p k (z,r))
        (coordinateOperator S hS p k (z,t+(-t)*s)
          (scaledEndpoint S hS p k (z,t+(-t)*s))) (t+(-t)*s) := by
    intro s hs
    have ha : |t+(-t)*s| ≤ |t| := by
      rw [show t+(-t)*s = t*(1-s) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (mul_le_mul_of_nonneg_left (show 1-s ≤ 1 by linarith [hs.1]) (abs_nonneg t)).trans_eq (mul_one _)
    exact (hd (t+(-t)*s) (abs_lt.mp (ha.trans_lt (abs_lt.mpr htδ)))).1
  have hrev := reverseEndpoint_eq_inverse_of_actual_curve S hS p k hI hbox z t hnbox.1 hnbox.2
    (fun r => scaledEndpoint S hS p k (z,r)) (scaledEndpoint_zero S hS p k z) Q hQt hf
  rw [hrev, ←hQt]
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    exact Q.symm_apply_apply v
  · apply ContinuousLinearMap.ext
    intro v
    exact Q.apply_symm_apply v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actualEndpoint_local_reverse_identities
