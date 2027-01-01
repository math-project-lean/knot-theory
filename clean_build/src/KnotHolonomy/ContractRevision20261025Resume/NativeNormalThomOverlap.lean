import KnotHolonomy.ContractRevision20261025.NativeNormalThomLocal
import KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureGluing

/-!
Actual overlap of the original local ambient Thom tensors. The common original
angularForm supplies the off-axis covector transformation. Its exterior
derivative transforms by the actual chart derivative; second derivatives of
that chart transition are retained and cancel by symmetry. Continuity then
extends the equality through the actual codimension-two axis.

No transition is presumed fiber-linear, no desired tensor gluing is a premise,
and no zero extension at the boundary of the union of chart targets is asserted.
The global SmoothAmbientTwoForm and relative Euler obligations remain separate.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions

namespace KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap
open KnotHolonomy.ContractRevision20261025
open NativeNormalAngularCartan NativeNormalCurvatureTensor NativeNormalThomLocal

def cartan4 (a : Model 4 → Model 4 →L[ℝ] ℝ) (z u v : Model 4) : ℝ :=
  fderiv ℝ a z u v - fderiv ℝ a z v u

def pullbackCovector (a : Model 4 → Model 4 →L[ℝ] ℝ)
    (f : Model 4 → Model 4) (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  (a (f z)).comp (fderiv ℝ f z)

theorem pullbackCovector_derivative
    (a : Model 4 → Model 4 →L[ℝ] ℝ) (f : Model 4 → Model 4) (z u v : Model 4)
    (ha : ContDiffAt ℝ ∞ a (f z)) (hf : ContDiffAt ℝ ∞ f z) :
    fderiv ℝ (pullbackCovector a f) z u v =
      a (f z) (fderiv ℝ (fderiv ℝ f) z u v) +
        fderiv ℝ a (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) := by
  have haf := (ha.differentiableAt (by simp)).hasFDerivAt.comp z
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hdf := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h := congrArg (fun L : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ => L u v)
    (haf.clm_comp hdf.hasFDerivAt).fderiv
  exact h

theorem cartan4_pullback
    (a : Model 4 → Model 4 →L[ℝ] ℝ) (f : Model 4 → Model 4) (z u v : Model 4)
    (ha : ContDiffAt ℝ ∞ a (f z)) (hf : ContDiffAt ℝ ∞ f z) :
    cartan4 (pullbackCovector a f) z u v =
      cartan4 a (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) := by
  unfold cartan4
  rw [pullbackCovector_derivative a f z u v ha hf,
    pullbackCovector_derivative a f z v u ha hf]
  have hs := (hf.isSymmSndFDerivAt (by simp)).eq u v
  rw [hs]
  ring

theorem fderiv_covector_eval (a : Model 4 → Model 4 →L[ℝ] ℝ) (z u v : Model 4)
    (ha : DifferentiableAt ℝ a z) :
    fderiv ℝ (fun y => a y v) z u = fderiv ℝ a z u v := by
  have h := congrArg (fun L : Model 4 →L[ℝ] ℝ => L u)
    (ha.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] using h

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The literal original cutoff angular covector in one actual normal chart. -/
def localAngular (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d)
    (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  S.cutoff (normalRadius z) •
    (angularCovector z + connectionCovector (S.metricData.normalConnections s) z)

theorem localAngular_apply (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (z v : Model 4) :
    localAngular S s z v = S.cutoff (normalRadius z) *
      (angularCoefficient z v +
        S.metricData.normalConnections s (baseCoordinates z) (baseCoordinates v)) := by
  change S.cutoff (normalRadius z) *
    (angularCovector z v + connectionCovector (S.metricData.normalConnections s) z v) = _
  rw [angularCovector_apply, connectionCovector_apply]

theorem localAngular_smoothAt (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (z : Model 4)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ContDiffAt ℝ ∞ (localAngular S s) z := by
  have h2 := (coordinateProjection 2).contDiff.contDiffAt (n := ∞) (x := z)
  have h3 := (coordinateProjection 3).contDiff.contDiffAt (n := ∞) (x := z)
  have hang : ContDiffAt ℝ ∞ angularCovector z :=
    (((h2.pow 2).add (h3.pow 2)).inv (normal_square_ne_zero z hn)).smul
      ((h2.smul contDiffAt_const).sub (h3.smul contDiffAt_const))
  have hconn : ContDiffAt ℝ ∞
      (connectionCovector (S.metricData.normalConnections s)) z :=
    ((hS.metric.2.1.2.1 s).contDiffAt.comp z
      baseProjection.contDiff.contDiffAt).clm_comp contDiffAt_const
  exact (hS.angular.2.1.contDiffAt.comp z (normalRadius_smoothAt z hn)).smul
    (hang.add hconn)

def chartTransition (G : Completion.Geometry d) (C D : AdaptedNormalChart G)
    (z : Model 4) : Model 4 := D.chart.symm (C.chart z)

theorem chartTransition_contDiffAt (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hy : C.chart z ∈ D.chart.target) :
    ContDiffAt ℝ ∞ (chartTransition G C D) z :=
  NativeNormalCurvatureTensor.chartTransition_smoothAt G C D z hz hy

theorem chartTransition_off_axis (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hy : C.chart z ∈ D.chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ¬ (chartTransition G C D z 2 = 0 ∧ chartTransition G C D z 3 = 0) := by
  intro ht
  have hm : D.chart (chartTransition G C D z) ∈ range (Completion.surfaceMap d) :=
    (D.surface_iff _ (D.chart.map_target hy)).mpr ht
  change D.chart (D.chart.symm (C.chart z)) ∈ range (Completion.surfaceMap d) at hm
  rw [D.chart.right_inv hy] at hm
  exact hn ((C.surface_iff z hz).mp hm)

theorem chartTransition_inverse (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hy : C.chart z ∈ D.chart.target) :
    chartTransition G D C (chartTransition G C D z) = z := by
  unfold chartTransition
  rw [D.chart.right_inv hy, C.chart.left_inv hz]

/-- The full derivative of the actual transition, without a fiber-linear model. -/
theorem chartTransition_chart_derivative (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hy : C.chart z ∈ D.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : Model 4,
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) D.chart (chartTransition G C D z)
        (fderiv ℝ (chartTransition G C D) z v) =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z v := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro v
  have hD := D.smooth.contMDiffAt
    (D.chart.open_source.mem_nhds (D.chart.map_target hy))
  have hF := (chartTransition_contDiffAt G C D z hz hy).contMDiffAt
  have he : (D.chart ∘ chartTransition G C D) =ᶠ[𝓝 z] C.chart := by
    filter_upwards [(C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hz,hy⟩] with y h
    exact D.chart.right_inv h.2
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  have hcomp := mfderiv_comp_apply z (hD.mdifferentiableAt (by simp))
    (hF.mdifferentiableAt (by simp)) v
  rw [hd,mfderiv_eq_fderiv] at hcomp
  exact hcomp.symm

theorem chartTransition_inverse_derivative (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (q : Completion.Ambient d)
    (hC : q ∈ C.chart.target) (hD : q ∈ D.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) q,
      fderiv ℝ (chartTransition G C D) (C.chart.symm q)
        (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) C.chart.symm q v) =
      mfderiv (𝓡 4) 𝓘(ℝ,Model 4) D.chart.symm q v := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro v
  have hy : C.chart (C.chart.symm q) ∈ D.chart.target := by
    rw [C.chart.right_inv hC]
    exact hD
  have hF := (chartTransition_contDiffAt G C D (C.chart.symm q)
    (C.chart.map_target hC) hy).contMDiffAt
  have hi := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hC)
  have he : (chartTransition G C D ∘ C.chart.symm) =ᶠ[𝓝 q] D.chart.symm := by
    filter_upwards [C.chart.open_target.mem_nhds hC] with y hy
    change D.chart.symm (C.chart (C.chart.symm y)) = D.chart.symm y
    rw [C.chart.right_inv hy]
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,Model 4))
  have hcomp := mfderiv_comp_apply q (hF.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp)) v
  rw [hd,mfderiv_eq_fderiv] at hcomp
  exact hcomp.symm

/-- Covector covariance is derived from the same actual angularForm in both charts. -/
theorem original_localAngular_transition (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s t : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hy : (S.metricData.normalCharts s).chart z ∈ (S.metricData.normalCharts t).chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    localAngular S s z =
      pullbackCovector (localAngular S t)
        (chartTransition S.completion (S.metricData.normalCharts s) (S.metricData.normalCharts t)) z := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let C := S.metricData.normalCharts s
  let D := S.metricData.normalCharts t
  let F := chartTransition S.completion C D
  have hzt : F z ∈ D.chart.source := D.chart.map_target hy
  have hnt : ¬ (F z 2 = 0 ∧ F z 3 = 0) :=
    chartTransition_off_axis S.completion C D z hz hy hn
  have hp : normalChartPoint S.completion D (F z) hzt hnt =
      normalChartPoint S.completion C z hz hn := by
    apply Subtype.ext
    exact D.chart.right_inv hy
  ext v
  change localAngular S s z v = localAngular S t (F z) (fderiv ℝ F z v)
  have hs : S.angularForm (normalChartPoint S.completion C z hz hn)
      (normalChartVector S.completion C z hz hn v) = localAngular S s z v := by
    simpa only [localAngular_apply] using hS.angular.2.2.2.2.2 s z hz hn v
  have ht : S.angularForm (normalChartPoint S.completion D (F z) hzt hnt)
      (normalChartVector S.completion D (F z) hzt hnt (fderiv ℝ F z v)) =
      localAngular S t (F z) (fderiv ℝ F z v) := by
    simpa only [localAngular_apply] using hS.angular.2.2.2.2.2 t (F z) hzt hnt (fderiv ℝ F z v)
  have hv : S.angularForm (normalChartPoint S.completion D (F z) hzt hnt)
      (normalChartVector S.completion D (F z) hzt hnt (fderiv ℝ F z v)) =
      S.angularForm (normalChartPoint S.completion C z hz hn)
        (normalChartVector S.completion C z hz hn v) := by
    change S.angularForm (normalChartPoint S.completion D (F z) hzt hnt)
      (inclusionDerivativeInverse S.completion (normalChartPoint S.completion D (F z) hzt hnt)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) D.chart (F z) (fderiv ℝ F z v))) =
      S.angularForm (normalChartPoint S.completion C z hz hn)
        (inclusionDerivativeInverse S.completion (normalChartPoint S.completion C z hz hn)
          (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z v))
    rw [hp,chartTransition_chart_derivative S.completion C D z hz hy v]
  exact hs.symm.trans (hv.symm.trans ht)

theorem localThom_eq_cartan4 (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (z u v : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    localThomBilinear S.cutoff (S.metricData.normalConnections s) z u v =
      -(cartan4 (localAngular S s) z u v) / (2 * Real.pi) := by
  have he (w : Model 4) :
      (fun y => originalAngularPullback S s y w) =ᶠ[𝓝 z] (fun y => localAngular S s y w) :=
    (original_pullback_eventuallyEq S hS s z w hz hn).trans
      (Filter.Eventually.of_forall (fun y => (localAngular_apply S s y w).symm))
  have ha := (localAngular_smoothAt S hS s z hn).differentiableAt (by simp)
  rw [original_localThom_cartan S hS s z u v hz hn,
    (he v).fderiv_eq,(he u).fderiv_eq,
    fderiv_covector_eval (localAngular S s) z u v ha,
    fderiv_covector_eval (localAngular S s) z v u ha]
  rfl

theorem localThom_transition_off_axis (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s t : Completion.Surface d) (z u v : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hy : (S.metricData.normalCharts s).chart z ∈ (S.metricData.normalCharts t).chart.target)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    let F := chartTransition S.completion (S.metricData.normalCharts s) (S.metricData.normalCharts t)
    localThomBilinear S.cutoff (S.metricData.normalConnections s) z u v =
      localThomBilinear S.cutoff (S.metricData.normalConnections t) (F z)
        (fderiv ℝ F z u) (fderiv ℝ F z v) := by
  let C := S.metricData.normalCharts s
  let D := S.metricData.normalCharts t
  let F := chartTransition S.completion C D
  have hzt : F z ∈ D.chart.source := D.chart.map_target hy
  have hnt : ¬ (F z 2 = 0 ∧ F z 3 = 0) :=
    chartTransition_off_axis S.completion C D z hz hy hn
  have hF := chartTransition_contDiffAt S.completion C D z hz hy
  have he : (localAngular S s) =ᶠ[𝓝 z] pullbackCovector (localAngular S t) F := by
    filter_upwards [(C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hz,hy⟩,
      off_axis_eventually z hn] with y hhy hny
    exact original_localAngular_transition S hS s t y hhy.1 hhy.2 hny
  have hc : cartan4 (localAngular S s) z u v =
      cartan4 (localAngular S t) (F z) (fderiv ℝ F z u) (fderiv ℝ F z v) := by
    calc
      _ = cartan4 (pullbackCovector (localAngular S t) F) z u v := by
        unfold cartan4
        rw [he.fderiv_eq]
      _ = _ := cartan4_pullback (localAngular S t) F z u v
        (localAngular_smoothAt S hS t (F z) hnt) hF
  exact (localThom_eq_cartan4 S hS s z u v hz hn).trans
    ((congrArg (fun x : ℝ => -x / (2 * Real.pi)) hc).trans
      (localThom_eq_cartan4 S hS t (F z) (fderiv ℝ F z u) (fderiv ℝ F z v) hzt hnt).symm)

/-- Smoothness of the target-chart evaluation in the source coordinates,
including an axis point. The inverse transition supplies the actual vector fields. -/
theorem localThom_transition_evaluation_smoothAt (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s t : Completion.Surface d) (z u v : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hy : (S.metricData.normalCharts s).chart z ∈ (S.metricData.normalCharts t).chart.target) :
    let F := chartTransition S.completion (S.metricData.normalCharts s) (S.metricData.normalCharts t)
    ContDiffAt ℝ ∞ (fun y =>
      localThomBilinear S.cutoff (S.metricData.normalConnections t) (F y)
        (fderiv ℝ F y u) (fderiv ℝ F y v)) z := by
  let C := S.metricData.normalCharts s
  let D := S.metricData.normalCharts t
  let F := chartTransition S.completion C D
  let H := chartTransition S.completion D C
  have hzt : F z ∈ D.chart.source := D.chart.map_target hy
  have hy' : D.chart (F z) ∈ C.chart.target := by
    change D.chart (D.chart.symm (C.chart z)) ∈ C.chart.target
    rw [D.chart.right_inv hy]
    exact C.chart.map_source hz
  have hF : ContDiffAt ℝ ∞ F z := chartTransition_contDiffAt S.completion C D z hz hy
  have hH : ContDiffAt ℝ ∞ H (F z) := chartTransition_contDiffAt S.completion D C (F z) hzt hy'
  have hinv : H (F z) = z := chartTransition_inverse S.completion C D z hz hy
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) (H (F z)) := by
    rw [hinv]
    exact hF.fderiv_right (m := ∞) (by simp)
  let U : Model 4 → Model 4 := fun y => fderiv ℝ F (H y) u
  let V : Model 4 → Model 4 := fun y => fderiv ℝ F (H y) v
  have hU : ContDiffAt ℝ ∞ U (F z) :=
    (hd.comp (F z) hH).clm_apply contDiffAt_const
  have hV : ContDiffAt ℝ ∞ V (F z) :=
    (hd.comp (F z) hH).clm_apply contDiffAt_const
  have hlocal := original_localThom_evaluation_smoothAt S hS t U V (F z) hU hV
  have he : (fun y => localThomBilinear S.cutoff (S.metricData.normalConnections t)
      (F y) (fderiv ℝ F y u) (fderiv ℝ F y v)) =ᶠ[𝓝 z]
      (fun y => localThomBilinear S.cutoff (S.metricData.normalConnections t)
        (F y) (U (F y)) (V (F y))) := by
    filter_upwards [(C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hz,hy⟩] with y hhy
    dsimp only [U,V]
    rw [show H (F y) = y from chartTransition_inverse S.completion C D y hhy.1 hhy.2]
  exact (hlocal.comp z hF).congr_of_eventuallyEq he

/-- Full overlap covariance extends to the actual axis by continuity on the
open overlap and a genuine normal-coordinate sequence approaching that axis. -/
theorem localThom_transition (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s t : Completion.Surface d) (z u v : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hy : (S.metricData.normalCharts s).chart z ∈ (S.metricData.normalCharts t).chart.target) :
    let F := chartTransition S.completion (S.metricData.normalCharts s) (S.metricData.normalCharts t)
    localThomBilinear S.cutoff (S.metricData.normalConnections s) z u v =
      localThomBilinear S.cutoff (S.metricData.normalConnections t) (F z)
        (fderiv ℝ F z u) (fderiv ℝ F z v) := by
  by_cases hn : ¬ (z 2 = 0 ∧ z 3 = 0)
  · exact localThom_transition_off_axis S hS s t z u v hz hy hn
  have haxis : z 2 = 0 ∧ z 3 = 0 := not_not.mp hn
  let C := S.metricData.normalCharts s
  let D := S.metricData.normalCharts t
  let F := chartTransition S.completion C D
  let left : Model 4 → ℝ := fun y =>
    localThomBilinear S.cutoff (S.metricData.normalConnections s) y u v
  let right : Model 4 → ℝ := fun y =>
    localThomBilinear S.cutoff (S.metricData.normalConnections t) (F y)
      (fderiv ℝ F y u) (fderiv ℝ F y v)
  have hl : ContinuousAt left z :=
    (original_localThom_evaluation_smoothAt S hS s (fun _ => u) (fun _ => v) z
      contDiffAt_const contDiffAt_const).continuousAt
  have hr : ContinuousAt right z :=
    (localThom_transition_evaluation_smoothAt S hS s t z u v hz hy).continuousAt
  let path : ℝ → Model 4 := fun a => z + a • EuclideanSpace.basisFun (Fin 4) ℝ 2
  have hp : Continuous path := by fun_prop
  have hp0 : path 0 = z := by simp [path]
  have hpn : Tendsto path (𝓝 (0 : ℝ)) (𝓝 z) := by
    simpa only [hp0] using (hp.continuousAt (x := (0 : ℝ))).tendsto
  have hpt : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 z) := hpn.mono_left nhdsWithin_le_nhds
  have he : (fun a => left (path a)) =ᶠ[𝓝[>] (0 : ℝ)] (fun a => right (path a)) := by
    filter_upwards [hpt.eventually ((C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hz,hy⟩),
      (self_mem_nhdsWithin : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a)] with a hmem ha
    have hpa : path a 2 = a := by
      simp [path,haxis.1,EuclideanSpace.basisFun_apply]
    have hnon : ¬ (path a 2 = 0 ∧ path a 3 = 0) := by
      intro h
      exact (ne_of_gt ha) (hpa.symm.trans h.1)
    exact localThom_transition_off_axis S hS s t (path a) u v hmem.1 hmem.2 hnon
  exact tendsto_nhds_unique (hl.tendsto.comp hpt) ((hr.tendsto.comp hpt).congr' he.symm)

/-- The SAME ambient tensor in every actual normal-chart overlap, including
all ambient tangent directions on the actual embedded surface. -/
theorem chartThom_agrees (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s t : Completion.Surface d) (q : Completion.Ambient d)
    (hs : q ∈ (S.metricData.normalCharts s).chart.target)
    (ht : q ∈ (S.metricData.normalCharts t).chart.target) :
    chartThom S s q = chartThom S t q := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let C := S.metricData.normalCharts s
  let D := S.metricData.normalCharts t
  have hz : C.chart.symm q ∈ C.chart.source := C.chart.map_target hs
  have hy : C.chart (C.chart.symm q) ∈ D.chart.target := by
    rw [C.chart.right_inv hs]
    exact ht
  ext v
  rw [chartThom_apply,chartThom_apply]
  have h := localThom_transition S hS s t (C.chart.symm q)
    (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) C.chart.symm q (v 0))
    (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) C.chart.symm q (v 1)) hz hy
  dsimp only at h
  rw [chartTransition_inverse_derivative S.completion C D q hs ht (v 0),
    chartTransition_inverse_derivative S.completion C D q hs ht (v 1)] at h
  simpa only [chartTransition,C,D,(S.metricData.normalCharts s).chart.right_inv hs] using h

end KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap
