import KnotHolonomy.ContractRevision20261031.ActualScalarNormalZeroForcing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
Construct the required actual-tail patch and a compact smooth time cutoff
with a genuine plateau. The cutoff derivative vanishes on that patch by
calculation. No patch, cutoff, or forcing condition is added to Input.
SOURCE ONLY until matching native and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261031.ActualScalarNormalPlateauPatch
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeProductEndSmoothOneForm NativeEndTranslation PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart

def actualLocalTimeBump (t0 : ℝ) (ht0 : 1 < t0) : ContDiffBump t0 :=
  ⟨(t0-1)/4, (t0-1)/2, by linarith, by linarith⟩

theorem actualLocalTimeBump_data (t0 : ℝ) (ht0 : 1 < t0) :
    ContDiff ℝ ∞ (actualLocalTimeBump t0 ht0) ∧
    HasCompactSupport (actualLocalTimeBump t0 ht0) ∧
    tsupport (actualLocalTimeBump t0 ht0) ⊆ Ioi (1 : ℝ) ∧
    (∀ t, HasDerivAt (actualLocalTimeBump t0 ht0)
      (deriv (actualLocalTimeBump t0 ht0) t) t) ∧
    Continuous (deriv (actualLocalTimeBump t0 ht0)) := by
  let f := actualLocalTimeBump t0 ht0
  have hc : ContDiff ℝ ∞ f := f.contDiff
  refine ⟨hc,f.hasCompactSupport,?_,?_,hc.continuous_deriv (by simp)⟩
  · intro t ht
    rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at ht
    change |t-t0| ≤ (t0-1)/2 at ht
    have hh := (abs_le.mp ht).1
    change 1 < t
    linarith
  · intro t
    exact (hc.differentiable (by simp) t).hasDerivAt

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

/-- Continuity of the literal branched base is sufficient to construct
the full-cover plateau neighborhood at the selected actual end point. -/
theorem exists_actualScalarNormalPlateauPatch
    (s : Completion.Surface disk) (side : Bool) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart z0 ∈
      actualEndOpen S.completion side)
    (t0 : ℝ) (ht0 : 1 < t0)
    (hzt : actualAttachedTime disk
      (ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart z0) = t0) :
    ∃ U : Set (Model 4), IsOpen U ∧ z0 ∈ U ∧
      U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
      ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ U → ∃ p : NativeEndProduct K side, 1 < p.2.val ∧
          nativeProductEndPoint S.completion side p = coverPoint nu (S.atlas.charts s).chart z ∧
          actualLocalTimeBump t0 ht0 p.2.val = 1 ∧
          deriv (actualLocalTimeBump t0 ht0) p.2.val = 0 := by
  let C := S.atlas.charts s
  let W := ASDGeometry.uniformizingSource S.completion nu C.chart
  let base := ASDGeometry.uniformizingMap S.completion nu C.chart
  let f := actualLocalTimeBump t0 ht0
  let U := W ∩ base ⁻¹' ((actualEndOpen S.completion side : Set (Completion.Ambient disk)) ∩
    (actualAttachedTime disk) ⁻¹' Metric.ball t0 f.rIn)
  have hW : IsOpen W := ASDGeometry.uniformizingSource_isOpen S.completion nu C.chart
  have hb : ContinuousOn base W := C.chart.chart.continuousOn.comp
    (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousOn (fun z hz => hz)
  have hU : IsOpen U := hb.isOpen_inter_preimage hW
    ((actualEndOpen S.completion side).isOpen.inter
      (Metric.isOpen_ball.preimage (actualAttachedTime_continuous disk)))
  have hzU : z0 ∈ U := by
    refine ⟨hz0,hend,?_⟩
    change actualAttachedTime disk (base z0) ∈ Metric.ball t0 f.rIn
    rw [hzt]
    exact Metric.mem_ball_self f.rIn_pos
  refine ⟨U,hU,hzU,inter_subset_left,?_⟩
  intro z hz
  obtain ⟨p,hp⟩ := hz.2.1
  have hoff : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk) := by
    rw [hp]
    exact z.property.2
  let pp : NativeEndProduct K side :=
    (⟨p.1,(nativeOpenEnd_offAxis_iff S.completion side p).mp hoff⟩,p.2)
  have htime : actualAttachedTime disk (base z.val) = p.2.val := by
    rw [← hp]
    exact actualAttachedTime_openEnd_all disk side p
  have hball : p.2.val ∈ Metric.ball t0 f.rIn := by
    rw [← htime]
    exact hz.2.2
  have hpt : 1 < p.2.val := by
    have hd := Metric.mem_ball.mp hball
    rw [Real.dist_eq] at hd
    change |p.2.val-t0| < (t0-1)/4 at hd
    have hlo := (abs_lt.mp hd).1
    linarith
  refine ⟨pp,hpt,Subtype.ext hp,?_,?_⟩
  · exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hball)
  · change deriv f p.2.val = 0
    rw [(f.eventuallyEq_one_of_mem_ball hball).deriv_eq]
    exact deriv_const _ _

#print axioms actualLocalTimeBump_data
#print axioms exists_actualScalarNormalPlateauPatch
end KnotHolonomy.ContractRevision20261031.ActualScalarNormalPlateauPatch
end
