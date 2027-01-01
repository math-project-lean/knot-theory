import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ContinuousFilledGaugeRHS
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
theorem extend_le_dense_at {X : Type*} [TopologicalSpace X] {s : Set X} {x : X} (hx : x∈closure s)
    {F G : X → ℝ} (hf : ContinuousAt F x) (hg : ContinuousAt G x) (law : ∀ y∈s, F y≤G y) : F x≤G x := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact le_of_tendsto_of_tendsto hf.continuousWithinAt hg.continuousWithinAt (eventually_nhdsWithin_of_forall law)
theorem removable_physical_differential (O : Set (Model 4)) (oo : IsOpen O)
    (F : Model 4 → P) (L : Model 4 → Model 4 →L[ℝ] P) (cf : ContinuousOn F O)
    (c : Model 4) (hc : c∈O) (cl : ContinuousAt L c)
    (off : ∀ t∈O, normalProjection t ≠ 0 → HasFDerivAt F (L t) t) :
    HasFDerivAt F (L c) c := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have near : ∀ᶠ y in 𝓝 c, ‖L y - L c‖ < ε/2 :=
    (cl.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp (inter_mem (oo.mem_nhds hc) near)
  let G := fun y => F y - L c y
  let T := Metric.ball c r ∩ {t : Model 4 | normalProjection t ≠ 0}
  have d (y) (hy : y∈T) : HasFDerivAt G (L y - L c) y :=
    (off y (inc hy.1).1 hy.2).sub (L c).hasFDerivAt
  have k := puncturedBall_increment c r (ε/2) (half_pos hε).le G
    (fun y hy n => (d y ⟨hy,n⟩).differentiableAt) (fun y hy n v => by
      rw [(d y ⟨hy,n⟩).fderiv]
      exact ((L y-L c).le_opNorm v).trans (mul_le_mul_of_nonneg_right (inc hy).2.le (norm_nonneg _)))
  have den : Metric.ball c r ⊆ closure T := actualNormalComplement_dense.open_subset_closure_inter Metric.isOpen_ball
  have cg (y) (hy : y∈Metric.ball c r) : ContinuousAt G y :=
    (cf.continuousAt (oo.mem_nhds (inc hy).1)).sub (L c).continuous.continuousAt
  have hc' : c∈Metric.ball c r := Metric.mem_ball_self hr
  have one (y) (hy : y∈T) : ‖G y-G c‖ ≤ (2*(ε/2))*‖y-c‖ :=
    extend_le_dense_at (den hc') (continuousAt_const.sub (cg c hc')).norm
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id).norm) (fun z hz => k z y hz.1 hy.1 hz.2 hy.2)
  filter_upwards [Metric.ball_mem_nhds c hr] with y hy
  have h : ‖G y-G c‖ ≤ (2*(ε/2))*‖y-c‖ :=
    extend_le_dense_at (den hy) ((cg y hy).sub continuousAt_const).norm
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm) one
  have id : G y-G c=F y-F c-L c (y-c) := by dsimp [G]; rw [map_sub]; abel
  simpa only [id,show 2*(ε/2)=ε by ring] using h
#print axioms removable_physical_differential
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
