import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02ActualOriginalFixedEnds
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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

set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)


def ActualPiecewiseCurve.avoidsAxis {c x y : Model 4} {r : ℝ} (a : ActualPiecewiseCurve c r x y) : Prop :=
  match a with
  | .single f _ _ _ _ => ∀ t∈Icc (0:ℝ) 1,normalProjection (f t)≠0
  | .join a b => a.avoidsAxis ∧ b.avoidsAxis
def actualPuncturedCosts (c x y : Model 4) (r : ℝ) (g : CoordinateMetric) : Set ℝ :=
  {l | ∃a : ActualPiecewiseCurve c r x y,a.avoidsAxis ∧ a.length g=l}
theorem regularEdge_actual {c x y : Model 4} {r : ℝ} (h : PuncturedEdge c r x y)
    (g : CoordinateMetric) : ∃a : ActualPiecewiseCurve c r x y,a.avoidsAxis ∧ a.length g=segmentMetricLength g x y := by
  have hex : ∃a : ActualPiecewiseCurve c r (nativeSegment x y 0) (nativeSegment x y 1),
      a.avoidsAxis ∧ a.length g=segmentMetricLength g x y :=
    ⟨ActualPiecewiseCurve.single (nativeSegment x y) (fun _=>y-x) (fun s _=>nativeSegment_hasDerivAt x y s)
      continuousOn_const (fun s hs=>(h s hs).1),fun t ht=>(h t ht).2,rfl⟩
  rw [nativeSegment_initial,nativeSegment_terminal] at hex; exact hex
theorem regularPolygon_actual {c x y : Model 4} {r : ℝ} (g : CoordinateMetric) (ws : List (Model 4))
    (h : PuncturedPolygon c r x ws y) : polygonMetricLength g x ws y∈actualPuncturedCosts c x y r g := by
  induction ws generalizing x with
  | nil => exact regularEdge_actual h g
  | cons z ws ih =>
    obtain ⟨v,vo,hv⟩ := ih h.2
    obtain ⟨u,uo,hu⟩ := regularEdge_actual h.1 g
    exact ⟨.join u v,⟨uo,vo⟩,by simp only [ActualPiecewiseCurve.length,hu,hv,polygonMetricLength]⟩
theorem actualOriginalIntrinsicPiecewiseDistance (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    {c x₁ x₂ : Model 4} {r : ℝ} (h₁ : normalProjection x₁≠0) (h₂ : normalProjection x₂≠0) :
    sInf (fullCosts c x₁ x₂ r (m(p)))=sInf (actualPuncturedCosts c x₁ x₂ r (m(p))) := by
  let F := fullCosts c x₁ x₂ r (m(p))
  let P := actualPuncturedCosts c x₁ x₂ r (m(p))
  let K := puncturedPolygonCosts c x₁ x₂ r (m(p))
  have pf : P⊆F := by rintro l ⟨a,_,rfl⟩; exact ⟨a,rfl⟩
  have kp : K⊆P := by rintro l ⟨ws,h,rfl⟩; exact regularPolygon_actual _ ws h
  by_cases fn : F.Nonempty
  · obtain ⟨_,a,rfl⟩ := fn
    obtain ⟨⟨ws,hw,_⟩,eq⟩ := originalActualFixedEnds x d S hS p a h₁ h₂
    have kn : K.Nonempty := ⟨_,ws 0,hw 0,rfl⟩
    have fb : BddBelow F := by refine ⟨0,?_⟩; rintro _ ⟨b,rfl⟩; exact b.length_nonneg _
    exact le_antisymm (csInf_le_csInf fb (kn.mono kp) pf) (eq ▸ csInf_le_csInf (fb.mono pf) kn kp)
  · have fe := Set.not_nonempty_iff_eq_empty.mp fn
    have pe := Set.eq_empty_of_subset_empty (fe ▸ pf)
    change sInf F=sInf P; rw [fe,pe]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualOriginalIntrinsicPiecewiseDistance
