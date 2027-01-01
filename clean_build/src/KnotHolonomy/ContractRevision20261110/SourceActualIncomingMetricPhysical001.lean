import KnotHolonomy.ContractRevision20261110.SourceActualIncomingOriginalMeasure001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoverDerivative001
import KnotHolonomy.ContractRevision20261110.SourcePartialMetricPullback001
import KnotHolonomy.ContractRevision20261110.SourceSmoothMetricQuadratic

/-!
The off-axis metric branch is the actual original metric pulled back by
the SAME fixed C_n and the SAME incoming radial overlap. The original
physical source is preserved by C_n because both its actual norm and
its fixed divisor are preserved. Local smooth inverses come from the
already proved C_n inverse theorem and literal open inclusions.

The ambient totalization below is used only on its proved open source.
Its values away from that source carry no physical assertion. It is
introduced to glue tensors on the SAME ball tangent bundle, and its
all-tangent derivative readback is explicit. No new SOURCE premise is
introduced. UNBUILT: same-source compilation and owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold Bundle Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricPhysical001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingAttachment001
open SourceActualIncomingOriginalMeasure001 SourceActualIncomingCoverDerivative001
open SourceOpenInclusionSmooth001 SourcePartialMetricPullback001 SourceSmoothMetricQuadratic

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def incomingMetricCoveredProjection (n : ℕ) (q : incomingOriginalMeasureCollarOpen x d) :
    incomingOriginalMeasureCollarOpen x d :=
  ⟨incomingNativeBallMap n q.val, by
    apply (incomingOriginalMeasureCollarOpen_iff x d _).mpr
    have hq := (incomingOriginalMeasureCollarOpen_iff x d q.val).mp q.property
    refine ⟨?_, ?_⟩
    · change (1 / 2 : ℝ) < ‖incomingNativeCover n q.val.val‖
      rw [incomingNativeCover_norm]
      exact hq.1
    · intro hz
      exact hq.2 ((incomingNativeBallMap_divisor_iff n q.val).mp hz)⟩

theorem incomingMetricCoveredProjection_value (n : ℕ)
    (q : incomingOriginalMeasureCollarOpen x d) :
    (incomingMetricCoveredProjection x d n q).val = incomingNativeBallMap n q.val := rfl

theorem incomingMetricCollar_normal_ne_zero (q : incomingOriginalMeasureCollarOpen x d) :
    incomingNormalCoordinate q.val.val ≠ 0 := by
  intro hz
  exact q.property.2 ((incomingNormalCoordinate_zero_iff q.val.val).mp hz)

def incomingMetricCollarAmbientInclusion (a : incomingOriginalMeasureCollarOpen x d) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) (incomingOriginalMeasureCollarOpen x d) E4 ∞ :=
  (openInclusionPartialDiffeomorph (𝓡 4) (incomingOriginalMeasureCollarOpen x d) a).trans
    (openInclusionPartialDiffeomorph (𝓡 4) incomingCapBall a.val)

theorem incomingMetricCollarAmbientInclusion_apply
    (a q : incomingOriginalMeasureCollarOpen x d) :
    incomingMetricCollarAmbientInclusion x d a q = q.val.val := rfl

theorem incomingMetricCollarAmbientInclusion_source
    (a q : incomingOriginalMeasureCollarOpen x d) :
    q ∈ (incomingMetricCollarAmbientInclusion x d a).source :=
  ⟨mem_univ _, mem_univ _⟩

theorem incomingMetricCoveredProjection_localDiffeomorph (n : ℕ) (hn : 0 < n)
    (q : incomingOriginalMeasureCollarOpen x d) :
    ∃ e : PartialDiffeomorph (𝓡 4) (𝓡 4)
        (incomingOriginalMeasureCollarOpen x d) (incomingOriginalMeasureCollarOpen x d) ∞,
      q ∈ e.source ∧ ∀ y, e y = incomingMetricCoveredProjection x d n y := by
  obtain ⟨f, hf, hq, _, hfs, hfi⟩ := incomingNativeCover_exists_localInverse n hn q.val.val
    (incomingMetricCollar_normal_ne_zero x d q)
  let f' : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞ :=
    { f.toPartialEquiv with
      open_source := f.open_source
      open_target := f.open_target
      contMDiffOn_toFun := hfs.contMDiffOn
      contMDiffOn_invFun := hfi.contMDiffOn }
  let J := incomingMetricCollarAmbientInclusion x d q
  let e := (J.trans f').trans J.symm
  have hread (y : incomingOriginalMeasureCollarOpen x d) :
      f' (J y) = J (incomingMetricCoveredProjection x d n y) := hf y.val.val
  have htarget : f' (J q) ∈ J.target := by
    rw [hread]
    exact J.map_source (incomingMetricCollarAmbientInclusion_source x d q _)
  refine ⟨e, ⟨⟨incomingMetricCollarAmbientInclusion_source x d q q, hq⟩, htarget⟩, ?_⟩
  intro y
  change J.symm (f' (J y)) = _
  rw [hread]
  exact J.left_inv (incomingMetricCollarAmbientInclusion_source x d q _)

theorem incomingMetricCoveredProjection_smooth (n : ℕ) (hn : 0 < n) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingMetricCoveredProjection x d n) := by
  intro q
  obtain ⟨e, hq, he⟩ := incomingMetricCoveredProjection_localDiffeomorph x d n hn q
  have hfun : (e : _ → _) = incomingMetricCoveredProjection x d n := funext he
  rw [←hfun]
  exact (e.contMDiffOn_toFun q hq).contMDiffAt (e.open_source.mem_nhds hq)

theorem incomingMetricCoveredProjection_derivative_bijective (n : ℕ) (hn : 0 < n)
    (q : incomingOriginalMeasureCollarOpen x d) :
    Bijective (mfderiv (𝓡 4) (𝓡 4) (incomingMetricCoveredProjection x d n) q) := by
  obtain ⟨e, hq, he⟩ := incomingMetricCoveredProjection_localDiffeomorph x d n hn q
  have hfun : (e : _ → _) = incomingMetricCoveredProjection x d n := funext he
  let L := (e.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ hq).mfderivToContinuousLinearEquiv (by simp)
  rw [←hfun]
  exact L.bijective

def incomingMetricCollarAnchor : incomingOriginalMeasureCollarOpen x d :=
  ⟨⟨incomingNormalEmbedding (3 / 4 : ℂ), by
    change dist (incomingNormalEmbedding (3 / 4 : ℂ)) 0 < 1
    rw [dist_zero_right, incomingNormalEmbedding.norm_map]
    norm_num⟩, by
    apply (incomingOriginalMeasureCollarOpen_iff x d _).mpr
    constructor
    · change (1 / 2 : ℝ) < ‖incomingNormalEmbedding (3 / 4 : ℂ)‖
      rw [incomingNormalEmbedding.norm_map]
      norm_num
    · intro hz
      have h := (incomingNormalCoordinate_zero_iff _).mpr hz
      rw [incomingNormalCoordinate_embedding] at h
      norm_num at h⟩

def incomingMetricCollarInclusion :
    PartialDiffeomorph (𝓡 4) (𝓡 4) (incomingOriginalMeasureCollarOpen x d) incomingCapBall ∞ :=
  openInclusionPartialDiffeomorph (𝓡 4) (incomingOriginalMeasureCollarOpen x d)
    (incomingMetricCollarAnchor x d)

theorem incomingMetricCollarInclusion_target :
    (incomingMetricCollarInclusion x d).target = (incomingOriginalMeasureCollarOpen x d : Set incomingCapBall) :=
  openInclusionPartialDiffeomorph_target (𝓡 4) (incomingOriginalMeasureCollarOpen x d)
    (incomingMetricCollarAnchor x d)

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega) (hnu : 0 < nu)

def incomingMetricCoveredPhysical (q : incomingOriginalMeasureCollarOpen x d) :
    ASDGeometry.Complement S.completion :=
  incomingOriginalMeasurePoint x d S.completion (incomingMetricCoveredProjection x d nu q)

theorem incomingMetricCoveredPhysical_readback (q : incomingOriginalMeasureCollarOpen x d) :
    (incomingMetricCoveredPhysical x d S q).val =
      (actualIncomingOverlap x d S.completion (incomingNativeBallMap nu q.val)).val := rfl

include hnu in
theorem incomingMetricCoveredPhysical_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (incomingMetricCoveredPhysical x d S) :=
  (incomingOriginalMeasurePoint_smooth x d S.completion).comp
    (incomingMetricCoveredProjection_smooth x d nu hnu)

include hnu in
theorem incomingMetricCoveredPhysical_derivative_bijective
    (q : incomingOriginalMeasureCollarOpen x d) :
    Bijective (mfderiv (𝓡 4) (𝓡 4) (incomingMetricCoveredPhysical x d S) q) := by
  change Bijective (mfderiv (𝓡 4) (𝓡 4)
    (incomingOriginalMeasurePoint x d S.completion ∘ incomingMetricCoveredProjection x d nu) q)
  rw [mfderiv_comp q
    ((incomingOriginalMeasurePoint_smooth x d S.completion).mdifferentiable (by simp) _)
    ((incomingMetricCoveredProjection_smooth x d nu hnu).mdifferentiable (by simp) q)]
  exact (incomingOriginalMeasurePoint_mfderiv_bijective x d S.completion _).comp
    (incomingMetricCoveredProjection_derivative_bijective x d nu hnu q)

def incomingMetricCoveredTensor (q : incomingOriginalMeasureCollarOpen x d) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  smoothTensorPullback (𝓡 4) (𝓡 4) (incomingMetricCoveredPhysical x d S) S.metricData.metric.tensor q

theorem incomingMetricCoveredTensor_symmetric (q : incomingOriginalMeasureCollarOpen x d)
    (u v : TangentSpace (𝓡 4) q) :
    incomingMetricCoveredTensor x d S q u v = incomingMetricCoveredTensor x d S q v u :=
  S.metricData.metric.symmetric _ _ _

include hnu in
theorem incomingMetricCoveredTensor_positive (q : incomingOriginalMeasureCollarOpen x d)
    (u : TangentSpace (𝓡 4) q) (hu : u ≠ 0) :
    0 < incomingMetricCoveredTensor x d S q u u := by
  apply S.metricData.metric.positive
  intro hz
  exact hu ((incomingMetricCoveredPhysical_derivative_bijective x d S hnu q).1
    (hz.trans (map_zero _).symm))

include hnu in
theorem incomingMetricCoveredTensor_quadratic_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (incomingOriginalMeasureCollarOpen x d) =>
        incomingMetricCoveredTensor x d S z.proj z.2 z.2) :=
  smoothTensorPullback_quadratic_smooth (𝓡 4) (𝓡 4) (incomingMetricCoveredPhysical x d S)
    (incomingMetricCoveredPhysical_smooth x d S hnu) S.metricData.metric.tensor
    (smoothMetricQuadratic_contMDiff S.metricData.metric)

def incomingMetricPhysicalTotal (y : incomingCapBall) : ASDGeometry.Complement S.completion :=
  incomingMetricCoveredPhysical x d S ((incomingMetricCollarInclusion x d).symm y)

theorem incomingMetricPhysicalTotal_on (q : incomingOriginalMeasureCollarOpen x d) :
    incomingMetricPhysicalTotal x d S q.val = incomingMetricCoveredPhysical x d S q := by
  unfold incomingMetricPhysicalTotal
  rw [show (incomingMetricCollarInclusion x d).symm q.val = q from
    openInclusionPartialDiffeomorph_inverse (𝓡 4) (incomingOriginalMeasureCollarOpen x d)
      (incomingMetricCollarAnchor x d) q]

theorem incomingMetricPhysicalTotal_readback (y : incomingCapBall)
    (hy : y ∈ incomingOriginalMeasureCollarOpen x d) :
    (incomingMetricPhysicalTotal x d S y).val =
      (actualIncomingOverlap x d S.completion (incomingNativeBallMap nu y)).val := by
  have h := incomingMetricPhysicalTotal_on x d S ⟨y, hy⟩
  exact (congrArg Subtype.val h).trans (incomingMetricCoveredPhysical_readback x d S ⟨y, hy⟩)

include hnu in
theorem incomingMetricPhysicalTotal_smoothOn :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (incomingMetricPhysicalTotal x d S)
      (incomingOriginalMeasureCollarOpen x d) := by
  have hi := (incomingMetricCollarInclusion x d).contMDiffOn_invFun
  rw [incomingMetricCollarInclusion_target] at hi
  exact (incomingMetricCoveredPhysical_smooth x d S hnu).comp_contMDiffOn hi

def incomingMetricPhysicalTensor (y : incomingCapBall) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ :=
  partialInverseMetric (𝓡 4) (incomingMetricCollarInclusion x d) (incomingMetricCoveredTensor x d S) y

theorem incomingMetricPhysicalTensor_symmetric (y : incomingCapBall)
    (u v : TangentSpace (𝓡 4) y) :
    incomingMetricPhysicalTensor x d S y u v = incomingMetricPhysicalTensor x d S y v u :=
  partialInverseMetric_symmetric (𝓡 4) (incomingMetricCollarInclusion x d)
    (incomingMetricCoveredTensor x d S) (incomingMetricCoveredTensor_symmetric x d S) y u v

include hnu in
theorem incomingMetricPhysicalTensor_positive (y : incomingCapBall)
    (hy : y ∈ incomingOriginalMeasureCollarOpen x d)
    (u : TangentSpace (𝓡 4) y) (hu : u ≠ 0) :
    0 < incomingMetricPhysicalTensor x d S y u u := by
  apply partialInverseMetric_positive (𝓡 4) (incomingMetricCollarInclusion x d)
    (incomingMetricCoveredTensor x d S) (incomingMetricCoveredTensor_positive x d S hnu) y _ u hu
  rwa [incomingMetricCollarInclusion_target]

include hnu in
theorem incomingMetricPhysicalTensor_quadratic_smoothOn :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall =>
        incomingMetricPhysicalTensor x d S z.proj z.2 z.2)
      {z | z.proj ∈ incomingOriginalMeasureCollarOpen x d} := by
  have h : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall =>
        incomingMetricPhysicalTensor x d S z.proj z.2 z.2)
      {z | z.proj ∈ (incomingMetricCollarInclusion x d).target} :=
    partialInverseMetric_quadratic_smoothOn (𝓡 4) (incomingMetricCollarInclusion x d)
      (incomingMetricCoveredTensor x d S) (incomingMetricCoveredTensor_quadratic_smooth x d S hnu)
  rw [incomingMetricCollarInclusion_target] at h
  exact h

include hnu in
theorem incomingMetricPhysicalTensor_actual_pullback (y : incomingCapBall)
    (hy : y ∈ incomingOriginalMeasureCollarOpen x d) (u v : TangentSpace (𝓡 4) y) :
    incomingMetricPhysicalTensor x d S y u v =
      S.metricData.metric.tensor (incomingMetricPhysicalTotal x d S y)
        (mfderiv (𝓡 4) (𝓡 4) (incomingMetricPhysicalTotal x d S) y u)
        (mfderiv (𝓡 4) (𝓡 4) (incomingMetricPhysicalTotal x d S) y v) := by
  have hym : y ∈ (incomingMetricCollarInclusion x d).target := by
    rwa [incomingMetricCollarInclusion_target]
  have hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      ((incomingMetricCollarInclusion x d).symm : incomingCapBall → incomingOriginalMeasureCollarOpen x d) y :=
    ((incomingMetricCollarInclusion x d).contMDiffOn_invFun y hym).contMDiffAt
      ((incomingMetricCollarInclusion x d).open_target.mem_nhds hym)
  have hD := mfderiv_comp y
    ((incomingMetricCoveredPhysical_smooth x d S hnu).mdifferentiable (by simp) _)
    (hi.mdifferentiableAt (by simp))
  change S.metricData.metric.tensor _
    (mfderiv (𝓡 4) (𝓡 4) (incomingMetricCoveredPhysical x d S) _
      (mfderiv (𝓡 4) (𝓡 4) (incomingMetricCollarInclusion x d).symm y u))
    (mfderiv (𝓡 4) (𝓡 4) (incomingMetricCoveredPhysical x d S) _
      (mfderiv (𝓡 4) (𝓡 4) (incomingMetricCollarInclusion x d).symm y v)) = _
  change _ = S.metricData.metric.tensor _
    (mfderiv (𝓡 4) (𝓡 4)
      (incomingMetricCoveredPhysical x d S ∘ (incomingMetricCollarInclusion x d).symm) y u)
    (mfderiv (𝓡 4) (𝓡 4)
      (incomingMetricCoveredPhysical x d S ∘ (incomingMetricCollarInclusion x d).symm) y v)
  rw [hD]
  rfl

#print axioms incomingMetricCoveredProjection_localDiffeomorph
#print axioms incomingMetricCoveredPhysical_derivative_bijective
#print axioms incomingMetricPhysicalTensor_positive
#print axioms incomingMetricPhysicalTensor_actual_pullback
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricPhysical001
