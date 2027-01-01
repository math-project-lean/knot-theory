import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14UniformReverse
import Mathlib.Analysis.Convex.Contractible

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
local instance boxTransportFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance boxTransportFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance boxTransportFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance boxTransportFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def fixedClockBox (δ : ℝ) : Set (Fin 4 → ℝ) := Metric.ball 0 δ

theorem fixedClockBox_zero {δ : ℝ} (hδ : 0 < δ) : (0 : Fin 4 → ℝ) ∈ fixedClockBox δ := by
  simpa only [fixedClockBox,Metric.mem_ball,dist_self] using hδ

theorem fixedClockBox_abs_lt {δ : ℝ} {a : Fin 4 → ℝ} (ha : a ∈ fixedClockBox δ) (k : Fin 4) :
    |a k| < δ := by
  have hn : ‖a‖ < δ := by simpa only [fixedClockBox,Metric.mem_ball,dist_zero_right] using ha
  exact (show |a k| ≤ ‖a‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a k).trans_lt hn

theorem fixedClockBox_simplyConnected {δ : ℝ} (hδ : 0 < δ) :
    SimplyConnectedSpace (fixedClockBox δ) := by
  letI : ContractibleSpace (fixedClockBox δ) :=
    (convex_ball (0 : Fin 4 → ℝ) δ).contractibleSpace ⟨0,fixedClockBox_zero hδ⟩
  infer_instance

theorem coordinateVertex_step (z : Model 4) (a : Fin 4 → ℝ) (k : Fin 4) :
    coordinatePath (coordinateVertex z a k.val) k (a k) = coordinateVertex z a (k.val+1) := by
  fin_cases k <;> simp [coordinatePath,coordinateVertex,Fin.sum_univ_succ,add_assoc]

theorem uniformFourCoordinateFrame_smoothOn (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1)
    (hK : ∀ k : Fin 4, Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ)) :
    ContDiffOn ℝ ∞ (fourCoordinateFrame S hS p z)
      (fixedClockBox δ ×ˢ (Set.univ : Set ActualModelEnd)) := by
  intro w hw
  have ha (i : Fin 4) : |w.1 i| ≤ δ := (fixedClockBox_abs_lt hw.1 i).le
  have hk (k : Fin 4) : ContDiffAt ℝ ∞
      (fun v : (Fin 4 → ℝ) × ActualModelEnd => coordinateStepFactor S hS p z v.1 k) w := by
    have hb := coordinateVertex_dist_le z w.1 k.val hδ.le ha
    have hb2 : dist (coordinateVertex z w.1 k.val) z ≤ 2*δ*nativeClockSize := by
      nlinarith [mul_nonneg hδ.le nativeClockSize_pos.le]
    have ht : w.1 k ∈ Ioo (-2*δ) (2*δ) := by
      have hh := abs_lt.mp (fixedClockBox_abs_lt hw.1 k)
      constructor <;> linarith [hh.1,hh.2]
    have hf := (uniformEndpoint_ODE S hS p z M hr hδ hgeo hPic hVol k (hK k).1 (hK k).2
      (coordinateVertex z w.1 k.val) hb2 (w.1 k) ht).1
    have hparam : ContDiff ℝ ∞ (fun v : (Fin 4 → ℝ) × ActualModelEnd =>
        (coordinateVertex z v.1 k.val,v.1 k)) :=
      ((coordinateVertex_smooth z k.val).comp contDiff_fst).prodMk
        ((contDiff_apply ℝ ℝ k).comp contDiff_fst)
    exact hf.comp (f := fun v : (Fin 4 → ℝ) × ActualModelEnd =>
      (coordinateVertex z v.1 k.val,v.1 k)) w hparam.contDiffAt
  have hcomp (f g : ((Fin 4 → ℝ) × ActualModelEnd) → ActualModelEnd)
      (hf : ContDiffAt ℝ ∞ f w) (hg : ContDiffAt ℝ ∞ g w) :
      ContDiffAt ℝ ∞ (fun v => (f v).comp (g v)) w :=
    ((ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).contDiff.contDiffAt.comp w hf).clm_apply hg
  exact (hcomp _ _ (hk 3) (hcomp _ _ (hk 2) (hcomp _ _ (hk 1)
    (hcomp _ _ (hk 0) contDiff_snd.contDiffAt)))).contDiffWithinAt

theorem uniformFourCoordinateFrame_bijective (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1)
    (hK : ∀ k : Fin 4, Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ))
    {a : Fin 4 → ℝ} (ha : a ∈ fixedClockBox δ) (Q : AdjointModel ≃L[ℝ] AdjointModel) :
    Function.Bijective (fourCoordinateFrame S hS p z (a,Q.toContinuousLinearMap)) := by
  have hk (k : Fin 4) : Function.Bijective (coordinateStepFactor S hS p z a k) := by
    have hb := coordinateVertex_dist_le z a k.val hδ.le (fun i => (fixedClockBox_abs_lt ha i).le)
    have hb2 : dist (coordinateVertex z a k.val) z ≤ 2*δ*nativeClockSize := by
      nlinarith [mul_nonneg hδ.le nativeClockSize_pos.le]
    have ht : a k ∈ Ioo (-2*δ) (2*δ) := by
      have hh := abs_lt.mp (fixedClockBox_abs_lt ha k)
      constructor <;> linarith [hh.1,hh.2]
    exact (uniformEndpoint_ODE S hS p z M hr hδ hgeo hPic hVol k (hK k).1 (hK k).2
      (coordinateVertex z a k.val) hb2 (a k) ht).2.2
  exact (hk 3).comp ((hk 2).comp ((hk 1).comp ((hk 0).comp Q.bijective)))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.fixedClockBox_simplyConnected
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateVertex_step
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformFourCoordinateFrame_smoothOn
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformFourCoordinateFrame_bijective
