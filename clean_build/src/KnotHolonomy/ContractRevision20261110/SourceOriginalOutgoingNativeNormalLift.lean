import KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalRatio
import KnotHolonomy.ContractRevision20261110.SourceNativeNonlinearLift

/-! The SAME original outgoing tube now supplies an actual punctured
normal lift, with exact projection and radius and a continuous extension
to the whole normal axis. Smoothness on that axis is not asserted here.
No punctured lift, ratio estimate, or extra chart is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNativeNormalLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalWinding
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open SourceOriginalOutgoingPositiveWinding SourcePositiveNormalRatio
open SourceOriginalOutgoingNormalRatio SourceNativeComplexCover SourceNativeNonlinearLift

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def actualOutgoingNativeNormalLift (hnu : 0<nu) (z : Model 2) (hz : 0<z 1) :
    Model 2 × ℂ → ℂ :=
  let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
  normalLift nu hnu (linearCoefficient (originalEndNormalComplexDerivative S.completion C true z))
    (originalOutgoingNormalFamily S.completion C z hz)

theorem actualOutgoingNativeNormalLift_axis (hnu : 0<nu)
    (z : Model 2) (hz : 0<z 1) (v : Model 2) :
    actualOutgoingNativeNormalLift S hnu z hz (v,0)=0 := normalLift_axis _ _ _ _ _

theorem actualOutgoingNativeNormalLift_ne_zero
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (hnu : 0<nu) (z : Model 2) (hz : 0<z 1)
    (q : Model 2 × ℂ) (hq : q.2≠0) :
    actualOutgoingNativeNormalLift S hnu z hz q≠0 := by
  apply normalLift_ne_zero nu hnu _ _ _ q hq
  exact positive_linearCoefficient_ne_zero _
    (actualOriginalOutgoingNormalComplexDerivative_positive S hS hPositive z hz)

theorem exists_actualOutgoingNativeNormalLift_neighborhood
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (hnu : 0<nu) (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
    let f := originalOutgoingNormalFamily S.completion C z hz
    let L := actualOutgoingNativeNormalLift S hnu z hz
    ∃ r : ℝ, 0<r ∧
      (∀ q∈Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r,
        nativeComplexCover nu (L q)=f (q.1,nativeComplexCover nu q.2)) ∧
      (∀ q∈Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r,
        ‖L q‖=‖f (q.1,nativeComplexCover nu q.2)‖) ∧
      ContDiffOn ℝ ∞ L ((Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r)∩{q | q.2≠0}) ∧
      ContinuousOn L (Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r) ∧
      ∀ q∈Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r,
        (q.1,nativeComplexCover nu q.2)∈originalOutgoingComplexChartSource S.completion C z hz := by
  let C := S.metricData.normalCharts (surfaceEndPoint (d := d) true z)
  let f := originalOutgoingNormalFamily S.completion C z hz
  let J := originalEndNormalComplexDerivative S.completion C true z
  let a := linearCoefficient J
  let L := actualOutgoingNativeNormalLift S hnu z hz
  have hJ : 0<(realMatrix J).det :=
    actualOriginalOutgoingNormalComplexDerivative_positive S hS hPositive z hz
  have ha : a≠0 := positive_linearCoefficient_ne_zero J hJ
  obtain ⟨r,hr,hf,hdom,hRatio⟩ :=
    exists_actualOutgoingNormalRatio_smooth_neighborhood S hS hPositive z hz
  let B : Set (Model 2 × ℂ) := Metric.ball z r ×ˢ Metric.ball (0 : ℂ) r
  have hB : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hBcover (q : Model 2 × ℂ) (hq : q∈B) : (q.1,nativeComplexCover nu q.2)∈B := by
    refine ⟨hq.1,?_⟩
    simpa only [Metric.mem_ball,dist_zero_right,nativeComplexCover_norm] using hq.2
  have hpos (q : Model 2 × ℂ) (hq : q∈B) (hqw : q.2≠0) :
      0<(normalLiftRatio nu a f q).re :=
    ((hRatio q.1 (Metric.mem_ball.mp hq.1)).2 (nativeComplexCover nu q.2)
      (nativeComplexCover_ne_zero nu hqw)
      (by simpa only [nativeComplexCover_norm,Metric.mem_ball,dist_zero_right] using hq.2)).2
  have hcover (q : Model 2 × ℂ) (hq : q∈B) :
      nativeComplexCover nu (L q)=f (q.1,nativeComplexCover nu q.2) := by
    rcases q with ⟨v,w⟩
    by_cases hw : w=0
    · subst w
      rw [show L (v,0)=0 from actualOutgoingNativeNormalLift_axis S hnu z hz v,
        nativeComplexCover_zero]
      exact (hRatio v (Metric.mem_ball.mp hq.1)).1.symm
    · exact normalLift_cover_of_ratio_pos nu hnu a ha f (v,w) hw (hpos (v,w) hq hw)
  have hnorm (q : Model 2 × ℂ) (hq : q∈B) :
      ‖L q‖=‖f (q.1,nativeComplexCover nu q.2)‖ := by
    rw [←nativeComplexCover_norm nu (L q),hcover q hq]
  have hsmooth (q : Model 2 × ℂ) (hq : q∈B) (hqw : q.2≠0) :
      ContDiffAt ℝ ∞ L q :=
    normalLift_smoothAt nu hnu a ha f q hqw
      (hf.contDiffAt (hB.mem_nhds (hBcover q hq))) (hpos q hq hqw)
  have hcontinuous : ContinuousOn L B := by
    rintro ⟨v,w⟩ hq
    by_cases hw : w=0
    · subst w
      exact (normalLift_continuousAt_axis_of_norm nu hnu a f v B (hB.mem_nhds hq)
        (hf.contDiffAt (hB.mem_nhds hq)).continuousAt
        (hRatio v (Metric.mem_ball.mp hq.1)).1 hnorm).continuousWithinAt
    · exact (hsmooth (v,w) hq hw).continuousAt.continuousWithinAt
  refine ⟨r,hr,hcover,hnorm,?_,hcontinuous,?_⟩
  · intro q hq
    exact (hsmooth q hq.1 hq.2).contDiffWithinAt
  · intro q hq
    exact hdom (hBcover q hq)

end KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNativeNormalLift
