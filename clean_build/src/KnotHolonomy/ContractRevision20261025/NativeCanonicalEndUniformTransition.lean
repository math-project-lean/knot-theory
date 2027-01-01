import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart

/-!
Actual normal-coordinate transitions between the canonical uniform charts of
the SAME original end tube in the SAME GIVEN completion.

The entire actual tube is injective. Consequently its unchanged normal-plane
coordinate is recovered by every inverse chart on its actual target. On a
genuine overlap the projected transition equals the original normal projection;
the actual derivative therefore gives identity normal transition. This
identity holds on an actual neighborhood of the original base point, so its
base derivative is zero.

The actual zero local normal connection then satisfies the literal original
normal-connection transformation formula within this canonical end-chart
family. This is not a comparison with any arbitrary existing MetricData family
and does not supply positive G-orientation, the metric cone identity, or gluing
to finite-core and seam charts. All fresh dependencies remain unqualified.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTransition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart

variable {K : Representative} {d : ImmersedDisk K}

theorem normalProjection_normalInclusion (v : Model 2) :
    normalProjection (normalInclusion v) = v := by
  rw [original_normalProjection_eq]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [endNormalCoordinates,normalInclusion,innerSL_apply_apply,
    EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

/-- Every actual inverse canonical chart recovers the SAME original normal
coordinate wherever the actual whole-tube point lies in that chart target. -/
theorem uniformEndNormalChart_inverse_normal (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) (q : EndTubeSource)
    (hq : q ∈ uniformEndSource K side)
    (hy : endTube d side q ∈ (uniformEndNormalChart G side c t).chart.target) :
    normalProjection ((uniformEndNormalChart G side c t).chart.symm (endTube d side q)) =
      q.1.2 := by
  let C := uniformEndNormalChart G side c t
  let L := endKnot (K := K) side
  let P := model4EndSourcePartial L c t
  let ξ := C.chart.symm (endTube d side q)
  have hξ : ξ ∈ C.chart.source := C.chart.map_target hy
  have hP : P ξ ∈ uniformEndSource K side := by
    rw [mem_uniformEndSource,model4EndSourcePartial_normal,← original_normalRadius_eq_norm]
    exact ((uniformEndNormalChart_source_iff G side c t ξ).mp hξ).2.2
  have he : endTube d side (P ξ) = endTube d side q :=
    (uniformEndNormalChart_apply G side c t ξ).symm.trans (C.chart.right_inv hy)
  have hi : P ξ = q := endTube_injOn_uniform G side hP hq he
  have hn := congrArg (fun p : EndTubeSource => p.1.2) hi
  change endNormalCoordinates ξ = q.1.2 at hn
  change normalProjection ξ = q.1.2
  rw [original_normalProjection_eq]
  exact hn

/-- Normal coordinates agree on the actual overlap, before any derivative. -/
theorem uniformEndChartTransition_normal (G : Completion.Geometry d) (side : Bool)
    (c c' : Circle) (t t' : Completion.PositiveTime) (z : Model 4)
    (hz : z ∈ (uniformEndNormalChart G side c t).chart.source)
    (hy : (uniformEndNormalChart G side c t).chart z ∈
      (uniformEndNormalChart G side c' t').chart.target) :
    normalProjection ((uniformEndNormalChart G side c' t').chart.symm
      ((uniformEndNormalChart G side c t).chart z)) = normalProjection z := by
  let q := model4EndSourcePartial (endKnot (K := K) side) c t z
  have hq : q ∈ uniformEndSource K side := by
    rw [mem_uniformEndSource,model4EndSourcePartial_normal,← original_normalRadius_eq_norm]
    exact ((uniformEndNormalChart_source_iff G side c t z).mp hz).2.2
  have htarget : endTube d side q ∈ (uniformEndNormalChart G side c' t').chart.target := by
    rw [← uniformEndNormalChart_apply G side c t z]
    exact hy
  rw [uniformEndNormalChart_apply]
  calc
    normalProjection ((uniformEndNormalChart G side c' t').chart.symm (endTube d side q)) =
        q.1.2 := uniformEndNormalChart_inverse_normal G side c' t' q hq htarget
    _ = normalProjection z := by
      rw [model4EndSourcePartial_normal,← original_normalProjection_eq]

/-- The original derivative-defined normal transition is identity. The
projected coordinate equality holds on an actual neighborhood before the
chain rule is applied; no transition value is assumed. -/
theorem uniformEndNormalTransition_identity (G : Completion.Geometry d) (side : Bool)
    (c c' : Circle) (t t' : Completion.PositiveTime) (x : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart G side c t).chart.source)
    (hy : (uniformEndNormalChart G side c t).chart (axisCoordinates x) ∈
      (uniformEndNormalChart G side c' t').chart.target) :
    normalTransition G (uniformEndNormalChart G side c t)
      (uniformEndNormalChart G side c' t') x = ContinuousLinearMap.id ℝ (Model 2) := by
  let C := uniformEndNormalChart G side c t
  let D := uniformEndNormalChart G side c' t'
  let z := axisCoordinates x
  let F : Model 4 → Model 4 := fun y => D.chart.symm (C.chart y)
  have hF : ContDiffAt ℝ ∞ F z := chartTransition_smoothAt G C D z hx hy
  have he : (fun y => normalProjection (F y)) =ᶠ[𝓝 z] (normalProjection : Model 4 → Model 2) := by
    filter_upwards [(C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hx,hy⟩] with y hy
    exact uniformEndChartTransition_normal G side c c' t t' y hy.1 hy.2
  have hd : fderiv ℝ (fun y => normalProjection (F y)) z =
      normalProjection.comp (fderiv ℝ F z) :=
    (normalProjection.hasFDerivAt.comp z (hF.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hp : fderiv ℝ (normalProjection : Model 4 → Model 2) z = normalProjection :=
    normalProjection.hasFDerivAt.fderiv
  rw [he.fderiv_eq,hp] at hd
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun A : Model 4 →L[ℝ] Model 2 => A (normalInclusion v)) hd
  change normalProjection (normalInclusion v) =
    normalProjection (fderiv ℝ F z (normalInclusion v)) at hv
  change normalProjection (fderiv ℝ F z (normalInclusion v)) = v
  exact hv.symm.trans (normalProjection_normalInclusion v)

/-- The local connection actually chosen in the original tube normal frame. -/
def endFlatNormalConnection : Model 2 → Model 2 →L[ℝ] ℝ := fun _ => 0

theorem endFlatNormalConnection_smooth : ContDiff ℝ ∞ endFlatNormalConnection := contDiff_const

/-- The literal original transformation law for this actual canonical family
and its actual zero local connections. It is not a statement about arbitrary
pre-existing MetricData or about positive ambient/surface orientation. -/
theorem uniformEndCharts_flatConnection_compatible (G : Completion.Geometry d) (side : Bool)
    (c c' : Circle) (t t' : Completion.PositiveTime) (x : Model 2)
    (hx : axisCoordinates x ∈ (uniformEndNormalChart G side c t).chart.source)
    (hy : (uniformEndNormalChart G side c t).chart (axisCoordinates x) ∈
      (uniformEndNormalChart G side c' t').chart.target) :
    let g := normalTransition G (uniformEndNormalChart G side c t)
      (uniformEndNormalChart G side c' t')
    let b := baseTransition G (uniformEndNormalChart G side c t)
      (uniformEndNormalChart G side c' t')
    PositiveOrthogonal (g x) ∧ ∀ v w : Model 2,
      (fderiv ℝ g x v) w +
        (endFlatNormalConnection (b x) (fderiv ℝ b x v)) • normalQuarterTurn (g x w) =
        (endFlatNormalConnection x v) • g x (normalQuarterTurn w) := by
  let C := uniformEndNormalChart G side c t
  let D := uniformEndNormalChart G side c' t'
  let g := normalTransition G C D
  let b := baseTransition G C D
  change PositiveOrthogonal (g x) ∧ ∀ v w : Model 2,
    (fderiv ℝ g x v) w +
      (endFlatNormalConnection (b x) (fderiv ℝ b x v)) • normalQuarterTurn (g x w) =
      (endFlatNormalConnection x v) • g x (normalQuarterTurn w)
  have hg : g x = ContinuousLinearMap.id ℝ (Model 2) :=
    uniformEndNormalTransition_identity G side c c' t t' x hx hy
  have he : g =ᶠ[𝓝 x] (fun _ : Model 2 => ContinuousLinearMap.id ℝ (Model 2)) := by
    filter_upwards [transition_overlap_eventually G C D x hx hy] with y hy
    exact uniformEndNormalTransition_identity G side c c' t t' y hy.1 hy.2
  have hd : fderiv ℝ g x = 0 := by
    rw [he.fderiv_eq,fderiv_const_apply]
  constructor
  · rw [hg]
    constructor
    · intro v w
      rfl
    · norm_num [EuclideanSpace.basisFun_apply]
  · intro v w
    rw [hd]
    simp [endFlatNormalConnection]

end KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTransition
