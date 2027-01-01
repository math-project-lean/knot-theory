import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25FixedEndpointGaugeIncrement
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SamePostingRegularBound
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
local notation "U" => outgoingPuncture x d S p₁ (a:=a) (r:=r)



include hS hAb hPositive D20 post in
theorem actual_outgoing_gauge_lipschitz (t₀ : Model 4) (h₀ : t₀ ∈ U) :
    ∃ (u v : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ u v),
    (∀ t ∈ U, u t = t ∧ v t = boxTotal f t) ∧
    ∀ c : Model 4, boxFits a r c → F₁ c ∈ actualEndOpen S.completion true →
      ∃ R K : ℝ, 0<R ∧ 0≤K ∧ ∀ z∈Metric.ball c R,∀ y∈Metric.ball c R,
      normalProjection z ≠ 0 → normalProjection y ≠ 0 → ∀ l : AdjointModel, ‖l‖ ≤ 1 →
        ‖gaugeAlong x d S p₁ p₂ u v dat y l - gaugeAlong x d S p₁ p₂ u v dat z l‖ ≤ K*‖y-z‖ := by
  obtain ⟨u,v,dat,reg,ctrl⟩ := actual_bound_on_posted_smooth_gauge x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ h₀
  refine ⟨u,v,dat,fun t ht => ⟨(reg t ht).1,(reg t ht).2.1⟩,?_⟩
  intro c hc hEnd
  obtain ⟨K,hK,bound⟩ := ctrl c hc
  have sc := (actualBox_post_at x d S p₁ p₂ f post c hc).1.1
  have cf : ContinuousAt F₁ c := ((C₁).chart.continuousOn.continuousAt ((C₁).chart.open_source.mem_nhds sc)).comp
    (normalUniformizingCoordinates_continuous n).continuousAt
  have en := cf.preimage_mem_nhds ((actualEndOpen S.completion true).isOpen.mem_nhds hEnd)
  obtain ⟨R,hR,rb⟩ := Metric.mem_nhds_iff.mp (inter_mem ((boxFits_open a r).mem_nhds hc) (inter_mem en bound))
  refine ⟨R,2*K,hR,mul_nonneg (by norm_num) hK,?_⟩
  intro z hz y hy nz ny l hl
  let G := fun t => gaugeAlong x d S p₁ p₂ u v dat t l
  have useU (t) (ht : t ∈ Metric.ball c R) (hn : normalProjection t ≠ 0) : t∈U :=
    ⟨(rb ht).1,hn,(rb ht).2.1⟩
  apply puncturedBall_increment c R K hK G (fun t ht hn => (reg _ (useU t ht hn)).2.2 l) _ z y hz hy nz ny
  intro t ht hn w
  have b := (rb ht).2.2 (useU t ht hn)
  by_cases zw : w=0
  · simp [zw]
  have pos := norm_pos_iff.mpr zw
  let w' := ‖w‖⁻¹ • w
  have hw' : ‖w'‖ ≤ 1 := by simp [w',norm_smul,Real.norm_eq_abs,abs_of_pos pos,inv_mul_cancel₀ pos.ne']
  have h := b w' hw' l hl
  have decomp : ‖w‖ • w' = w := by simp [w',smul_smul,pos.ne']
  calc ‖fderiv ℝ G t w‖ = ‖fderiv ℝ G t (‖w‖ • w')‖ := congrArg (fun v => ‖fderiv ℝ G t v‖) decomp.symm
       _ = ‖w‖ * ‖fderiv ℝ G t w'‖ := by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
       _ ≤ K*‖w‖ := (mul_le_mul_of_nonneg_left h pos.le).trans_eq (mul_comm _ _)
#print axioms actual_outgoing_gauge_lipschitz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
