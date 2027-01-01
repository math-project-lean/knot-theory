import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTransition

/-!
The original raw end-normal frame in ONE FIXED actual canonical chart.

The chart is chosen before the end parameter varies.  Its inverse recovers
the original normal fiber on an actual neighborhood of zero, so the original
derivative-defined transition is identity.  The target condition persists
on an actual neighborhood of the base parameter at every strictly positive
time.  Consequently the transition for this same fixed chart has derivative
zero.  No differentiation of a pointwise chart selector is used.

The first theorem applies to any actual adapted chart and supplies only the
actual target neighborhood.  The identity and derivative theorems apply to
the constructed canonical chart family.  They do not identify that family
with an existing Raw.metricData.normalCharts, replace its actual connection,
or conclude its rawEndConnectionRate, curvature, or tail integrability.

This source is a new candidate; no native qualification is claimed here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeCanonicalEndFixedFrameGerm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTransition

variable {K : Representative} {d : ImmersedDisk K}

/-- At a strictly positive original end time, one fixed actual chart target
contains the original tube points at all sufficiently nearby base parameters.
The positive-time clipping is used only to prove continuity and agrees with
the original tube on the displayed neighborhood; no end map is replaced. -/
theorem originalEndTube_target_eventually (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (side : Bool) (z v : Model 2)
    (hz : 0 < z 1) (hy : originalEndTube (d := d) side z v ∈ C.chart.target) :
    ∀ᶠ y : Model 2 in 𝓝 z,
      0 < y 1 ∧ originalEndTube (d := d) side y v ∈ C.chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let τ : Model 2 → Completion.PositiveTime := fun y =>
    ⟨max (y 1) (z 1 / 2), lt_of_lt_of_le (half_pos hz) (le_max_right _ _)⟩
  let q : Model 2 → EndTubeSource := fun y => ((Circle.exp (y 0), v), τ y)
  have hτ : Continuous τ := by
    apply Continuous.subtype_mk
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).max continuous_const
  have hq : Continuous q :=
    ((Circle.exp.continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).prodMk continuous_const).prodMk hτ
  have hf : Continuous (fun y : Model 2 => endTube d side (q y)) :=
    (endTube_smooth G side).continuous.comp hq
  have heq (y : Model 2) (h : z 1 / 2 < y 1) :
      endTube d side (q y) = originalEndTube (d := d) side y v := by
    have hy0 : 0 < y 1 := lt_trans (half_pos hz) h
    have ht : τ y = (⟨y 1, hy0⟩ : Completion.PositiveTime) := by
      apply Subtype.ext
      exact max_eq_left h.le
    change endTube d side ((Circle.exp (y 0), v), τ y) = _
    rw [ht]
    exact endTube_eq_originalEndTube side y v hy0
  have hzhalf : z 1 / 2 < z 1 := by linarith
  have h0 : endTube d side (q z) ∈ C.chart.target := by
    rw [heq z hzhalf]
    exact hy
  have htarget : ∀ᶠ y : Model 2 in 𝓝 z, endTube d side (q y) ∈ C.chart.target :=
    hf.continuousAt.preimage_mem_nhds (C.chart.open_target.mem_nhds h0)
  have hnear : ∀ᶠ y : Model 2 in 𝓝 z, z 1 / 2 < y 1 :=
    (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mem_nhds hzhalf
  filter_upwards [htarget, hnear] with y hyt hhalf
  refine ⟨lt_trans (half_pos hz) hhalf, ?_⟩
  rw [← heq y hhalf]
  exact hyt

/-- The actual inverse-normal fiber germ and its derivative, with the same
canonical chart fixed throughout.  This holds at every positive time at
which the zero fiber lies in that chart's actual target. -/
theorem uniformEnd_rawFiber_germ_and_transition
    (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) (z : Model 2)
    (hz : 0 < z 1)
    (hy : originalEndTube (d := d) side z 0 ∈
      (uniformEndNormalChart G side c t).chart.target) :
    let C := uniformEndNormalChart G side c t
    ((fun v : Model 2 => normalProjection
      (C.chart.symm (originalEndTube (d := d) side z v))) =ᶠ[𝓝 (0 : Model 2)] id) ∧
    endNormalTransitionInFrame G C (originalEndTube (d := d)) side z =
      ContinuousLinearMap.id ℝ (Model 2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := uniformEndNormalChart G side c t
  let f : Model 2 → Completion.Ambient d := originalEndTube (d := d) side z
  let τ : Completion.PositiveTime := ⟨z 1, hz⟩
  have hf : ContMDiff 𝓘(ℝ, Model 2) (𝓡 4) ∞ f := by
    have hp : ContMDiff 𝓘(ℝ, Model 2) endTubeModel ∞
        (fun v : Model 2 => ((Circle.exp (z 0), v), τ)) :=
      (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
    have hs := (endTube_smooth G side).comp hp
    have he : endTube d side ∘ (fun v : Model 2 => ((Circle.exp (z 0), v), τ)) = f :=
      funext (fun v => endTube_eq_originalEndTube side z v hz)
    rw [he] at hs
    exact hs
  have htarget : ∀ᶠ v : Model 2 in 𝓝 (0 : Model 2), f v ∈ C.chart.target :=
    hf.continuous.continuousAt.preimage_mem_nhds (C.chart.open_target.mem_nhds hy)
  have hradius : ∀ᶠ v : Model 2 in 𝓝 (0 : Model 2),
      ‖v‖ < tubeRadius (endKnot (K := K) side) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds
      (by
        change ‖(0 : Model 2)‖ < tubeRadius (endKnot (K := K) side)
        simpa only [norm_zero] using tubeRadius_pos (endKnot (K := K) side))
  have hgerm : (fun v : Model 2 => normalProjection (C.chart.symm (f v)))
      =ᶠ[𝓝 (0 : Model 2)] id := by
    filter_upwards [htarget, hradius] with v hvt hvr
    let q : EndTubeSource := ((Circle.exp (z 0), v), τ)
    have hq : q ∈ uniformEndSource K side := by
      rw [mem_uniformEndSource]
      exact hvr
    have he : endTube d side q = f v := endTube_eq_originalEndTube side z v hz
    have hqt : endTube d side q ∈ C.chart.target := by
      rw [he]
      exact hvt
    have hn := uniformEndNormalChart_inverse_normal G side c t q hq hqt
    rw [he] at hn
    exact hn
  have htransition : endNormalTransitionInFrame G C (originalEndTube (d := d)) side z =
      ContinuousLinearMap.id ℝ (Model 2) := by
    have hc := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hy)
    have hcf : ContDiffAt ℝ ∞ (fun v : Model 2 => C.chart.symm (f v)) 0 :=
      (hc.comp (0 : Model 2) (hf 0)).contDiffAt
    have hd : fderiv ℝ (fun v : Model 2 => normalProjection (C.chart.symm (f v))) 0 =
        normalProjection.comp (fderiv ℝ (fun v : Model 2 => C.chart.symm (f v)) 0) :=
      (normalProjection.hasFDerivAt.comp (0 : Model 2)
        (hcf.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hgerm.fderiv_eq, fderiv_id] at hd
    change normalProjection.comp (fderiv ℝ (fun v : Model 2 => C.chart.symm (f v)) 0) = _
    exact hd.symm
  exact ⟨hgerm, htransition⟩

/-- This is an equality on a base neighborhood for ONE FIXED chart, rather
than a statement made after choosing a different chart at each parameter. -/
theorem uniformEnd_rawTransition_eventually_identity
    (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) (z : Model 2)
    (hz : 0 < z 1)
    (hy : originalEndTube (d := d) side z 0 ∈
      (uniformEndNormalChart G side c t).chart.target) :
    endNormalTransitionInFrame G (uniformEndNormalChart G side c t)
      (originalEndTube (d := d)) side =ᶠ[𝓝 z]
      (fun _ : Model 2 => ContinuousLinearMap.id ℝ (Model 2)) := by
  filter_upwards [originalEndTube_target_eventually G
    (uniformEndNormalChart G side c t) side z 0 hz hy] with y hy
  exact (uniformEnd_rawFiber_germ_and_transition G side c t y hy.1 hy.2).2

/-- The derivative in the literal original end parameters is zero because
the SAME fixed-chart transition is identity on an actual neighborhood. -/
theorem uniformEnd_rawTransition_fderiv_zero
    (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) (z : Model 2)
    (hz : 0 < z 1)
    (hy : originalEndTube (d := d) side z 0 ∈
      (uniformEndNormalChart G side c t).chart.target) :
    fderiv ℝ (endNormalTransitionInFrame G (uniformEndNormalChart G side c t)
      (originalEndTube (d := d)) side) z = 0 := by
  rw [(uniformEnd_rawTransition_eventually_identity G side c t z hz hy).fderiv_eq,
    fderiv_const_apply]

end KnotHolonomy.ContractRevision20261025.NativeCanonicalEndFixedFrameGerm
