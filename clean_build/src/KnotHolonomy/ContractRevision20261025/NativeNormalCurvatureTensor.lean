import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan

/-! The exact local normal-curvature tensor and actual normal-chart calculus.
The original surface tangent-space carrier, actual chart/base transitions and
original normal connections are retained. Curvature covariance follows from
the differential transition law and symmetry of the actual second derivative.
This module does not construct a global representative, a positive normal
convention, a Thom form, an Euler/intersection comparison or a characteristic
integer. These remain separate original geometric obligations. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
namespace KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open NativeNormalAngularCartan
universe u v

/-- Continuous bilinear evaluation in the exact two-form carrier used by the
original normal convention. -/
def bilinearTwoForm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ where
  toFun := fun e => B (e 0) (e 1)
  map_update_add' := by
    intro _ e i x y
    fin_cases i <;> simp [map_add,add_apply]
  map_update_smul' := by
    intro _ e i c x
    fin_cases i <;> simp [map_smul,smul_apply]
  cont := by
    exact (B.continuous.comp (continuous_apply 0)).clm_apply (continuous_apply 1)

theorem bilinearTwoForm_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (e : Fin 2 → E) :
    bilinearTwoForm B e = B (e 0) (e 1) := rfl

def normalCurvatureBilinear (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (x : Model 2) : Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ :=
  fderiv ℝ a x - (fderiv ℝ a x).flip

theorem normalCurvatureBilinear_apply (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (x v w : Model 2) :
    normalCurvatureBilinear a x v w = localNormalCurvature a x v w := rfl

def normalCurvatureForm (a : Model 2 → Model 2 →L[ℝ] ℝ) (x : Model 2) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 2) ℝ :=
  bilinearTwoForm (normalCurvatureBilinear a x)

theorem normalCurvatureForm_apply (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (x : Model 2) (v : Fin 2 → Model 2) :
    normalCurvatureForm a x v = localNormalCurvature a x (v 0) (v 1) := rfl

theorem normalCurvatureBilinear_self (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (x v : Model 2) : normalCurvatureBilinear a x v v = 0 := by
  change (fderiv ℝ a x v) v - (fderiv ℝ a x v) v = 0
  exact sub_self _

theorem normalCurvatureBilinear_swap (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (x v w : Model 2) :
    normalCurvatureBilinear a x w v = - normalCurvatureBilinear a x v w := by
  change (fderiv ℝ a x w) v - (fderiv ℝ a x v) w =
    - ((fderiv ℝ a x v) w - (fderiv ℝ a x w) v)
  ring

def pullbackBilinear {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E F ℝ).flip L).comp (B.comp L)

theorem pullbackBilinear_apply {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L : E →L[ℝ] F) (u w : E) :
    pullbackBilinear B L u w = B (L u) (L w) := rfl

def normalCurvaturePullback {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (x : Model 2) (L : E →L[ℝ] Model 2) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  bilinearTwoForm (pullbackBilinear (normalCurvatureBilinear a x) L)

theorem normalCurvaturePullback_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (x : Model 2) (L : E →L[ℝ] Model 2) (v : Fin 2 → E) :
    normalCurvaturePullback a x L v = localNormalCurvature a x (L (v 0)) (L (v 1)) := rfl

theorem local_curvature_evaluation_smooth {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (g v w : E → Model 2) (hg : ContDiff ℝ ∞ g)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun p => localNormalCurvature a (g p) (v p) (w p)) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  change ContDiff ℝ ∞ (fun p => (fderiv ℝ a (g p) (v p)) (w p) -
    (fderiv ℝ a (g p) (w p)) (v p))
  exact (((hd.comp hg).clm_apply hv).clm_apply hw).sub
    (((hd.comp hg).clm_apply hw).clm_apply hv)

/-- Pullback of the actual real normal connection coefficient. -/
def pullbackConnection (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (b : Model 2 → Model 2) (x : Model 2) : Model 2 →L[ℝ] ℝ :=
  (a (b x)).comp (fderiv ℝ b x)

theorem pullbackConnection_derivative
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (b : Model 2 → Model 2) (x u w : Model 2)
    (ha : ContDiffAt ℝ ∞ a (b x)) (hb : ContDiffAt ℝ ∞ b x) :
    fderiv ℝ (pullbackConnection a b) x u w =
      a (b x) (fderiv ℝ (fderiv ℝ b) x u w) +
        fderiv ℝ a (b x) (fderiv ℝ b x u) (fderiv ℝ b x w) := by
  have hab := (ha.differentiableAt (by simp)).hasFDerivAt.comp x
    (hb.differentiableAt (by simp)).hasFDerivAt
  have hdb := (hb.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h := congrArg (fun L : Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ => L u w)
    (hab.clm_comp hdb.hasFDerivAt).fderiv
  exact h

/-- Exterior differentiation commutes with the actual coordinate pullback;
second derivatives of the coordinate change cancel by Schwarz symmetry. -/
theorem pullbackConnection_curvature
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (b : Model 2 → Model 2) (x u w : Model 2)
    (ha : ContDiffAt ℝ ∞ a (b x)) (hb : ContDiffAt ℝ ∞ b x) :
    localNormalCurvature (pullbackConnection a b) x u w =
      localNormalCurvature a (b x) (fderiv ℝ b x u) (fderiv ℝ b x w) := by
  change fderiv ℝ (pullbackConnection a b) x u w -
    fderiv ℝ (pullbackConnection a b) x w u = _
  rw [pullbackConnection_derivative a b x u w ha hb,
    pullbackConnection_derivative a b x w u ha hb]
  have hs := (hb.isSymmSndFDerivAt (by simp)).eq u w
  rw [hs]
  change _ = fderiv ℝ a (b x) (fderiv ℝ b x u) (fderiv ℝ b x w) -
    fderiv ℝ a (b x) (fderiv ℝ b x w) (fderiv ℝ b x u)
  ring

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The base coordinates of the SAME actual normal chart along the original
embedded completed surface. -/
def normalChartBase (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) :
    Completion.Surface d → Model 2 :=
  fun p => baseCoordinates ((S.metricData.normalCharts s).chart.symm (Completion.surfaceMap d p))

/-- The actual local curvature pulled into the original surface tangent spaces. -/
def chartCurvature (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) :
    SurfaceTwoForm S.completion := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  intro p
  exact (normalCurvatureForm (S.metricData.normalConnections s) (normalChartBase S s p)).compContinuousLinearMap
    (fun _ => (NormedSpace.fromTangentSpace (𝕜 := ℝ) (normalChartBase S s p)).toContinuousLinearMap.comp
      (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (normalChartBase S s) p))

theorem chartCurvature_apply (S : ASDSetup.Raw.{u} d nu omega)
    (s p : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
    chartCurvature S s p v = localNormalCurvature (S.metricData.normalConnections s)
      (normalChartBase S s p)
      (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (normalChartBase S s) p (v 0))
      (mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (normalChartBase S s) p (v 1)) := by
  intro v
  rfl

theorem normalChartBase_axis (S : ASDSetup.Raw.{u} d nu omega)
    (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.metricData.normalCharts s).chart.target) :
    axisCoordinates (normalChartBase S s p) =
      (S.metricData.normalCharts s).chart.symm (Completion.surfaceMap d p) := by
  let C := S.metricData.normalCharts s
  let z := C.chart.symm (Completion.surfaceMap d p)
  have hz : z ∈ C.chart.source := C.chart.map_target hp
  have hzp : C.chart z = Completion.surfaceMap d p := C.chart.right_inv hp
  have haxis : z 2 = 0 ∧ z 3 = 0 :=
    (C.surface_iff z hz).mp (by rw [hzp]; exact ⟨p,rfl⟩)
  exact NativeNormalMeridianPaths.axis_base z haxis.1 haxis.2

theorem normalChartBase_chart (S : ASDSetup.Raw.{u} d nu omega)
    (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.metricData.normalCharts s).chart.target) :
    (S.metricData.normalCharts s).chart (axisCoordinates (normalChartBase S s p)) =
      Completion.surfaceMap d p := by
  rw [normalChartBase_axis S s p hp]
  exact (S.metricData.normalCharts s).chart.right_inv hp

/-- The original transition function relates the actual base maps. -/
theorem normalChartBase_transition (S : ASDSetup.Raw.{u} d nu omega)
    (s t p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.metricData.normalCharts s).chart.target) :
    baseTransition S.completion (S.metricData.normalCharts s) (S.metricData.normalCharts t)
      (normalChartBase S s p) = normalChartBase S t p := by
  change baseCoordinates ((S.metricData.normalCharts t).chart.symm
    ((S.metricData.normalCharts s).chart (axisCoordinates (normalChartBase S s p)))) = _
  rw [normalChartBase_chart S s p hp]
  rfl


theorem normalChartBase_smoothAt (S : ASDSetup.Raw.{u} d nu omega)
    (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.metricData.normalCharts s).chart.target) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2) ∞ (normalChartBase S s) p := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  have hi := (S.metricData.normalCharts s).smooth_inverse.contMDiffAt
    ((S.metricData.normalCharts s).chart.open_target.mem_nhds hp)
  have hs := S.completion.surfaceEmbedding.contMDiff.contMDiffAt (x := p)
  exact baseProjection.contDiff.contMDiff.contMDiffAt.comp p (hi.comp p hs)

/-- Continuous-linear inclusion of the original tangent axis. -/
def axisInclusion : Model 2 →L[ℝ] Model 4 :=
  (EuclideanSpace.proj 0 : Model 2 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 0) +
    (EuclideanSpace.proj 1 : Model 2 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 1)

theorem axisInclusion_apply (x : Model 2) : axisInclusion x = axisCoordinates x := rfl

theorem chartTransition_smoothAt (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hy : C.chart z ∈ D.chart.target) :
    ContDiffAt ℝ ∞ (fun y : Model 4 => D.chart.symm (C.chart y)) z := by
  let := G.ambientCharts
  let := G.ambientManifold
  exact contMDiffAt_iff_contDiffAt.mp
    ((D.smooth_inverse.contMDiffAt (D.chart.open_target.mem_nhds hy)).comp z
      (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)))

theorem baseTransition_smoothAt (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    ContDiffAt ℝ ∞ (baseTransition G C D) x := by
  have h := (chartTransition_smoothAt G C D (axisCoordinates x) hx hy).comp x
    axisInclusion.contDiff.contDiffAt
  exact baseProjection.contDiff.contDiffAt.comp x h

theorem normalTransition_smoothAt (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    ContDiffAt ℝ ∞ (normalTransition G C D) x := by
  have h := ((chartTransition_smoothAt G C D (axisCoordinates x) hx hy).fderiv_right
    (m := ∞) (by simp)).comp x axisInclusion.contDiff.contDiffAt
  exact contDiffAt_const.clm_comp (h.clm_comp contDiffAt_const)

/-- The actual overlap remains valid in a neighborhood of each of its points. -/
theorem transition_overlap_eventually (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    ∀ᶠ y in 𝓝 x, axisCoordinates y ∈ C.chart.source ∧
      C.chart (axisCoordinates y) ∈ D.chart.target := by
  have ht : axisCoordinates x ∈ (C.chart.trans D.chart.symm).source := ⟨hx,hy⟩
  exact axisInclusion.continuous.continuousAt.preimage_mem_nhds
    ((C.chart.trans D.chart.symm).open_source.mem_nhds ht)

theorem second_transition_derivative_apply
    (g : Model 2 → Model 2 →L[ℝ] Model 2) (x u v w : Model 2)
    (hg : ContDiffAt ℝ ∞ g x) :
    fderiv ℝ (fun y => fderiv ℝ g y v w) x u =
      fderiv ℝ (fderiv ℝ g) x u v w := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h := congrArg (fun L : Model 2 →L[ℝ] Model 2 => L u)
    ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
      (hasFDerivAt_const w x)).fderiv
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add] using h

theorem transition_rate_derivative_apply
    (beta : Model 2 → Model 2 →L[ℝ] ℝ)
    (g : Model 2 → Model 2 →L[ℝ] Model 2) (J : Model 2 → Model 2)
    (x u v w : Model 2) (hb : DifferentiableAt ℝ beta x)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => beta y v • g y (J w)) x u =
      beta x v • fderiv ℝ g x u (J w) +
        fderiv ℝ beta x u v • g x (J w) := by
  have h := congrArg (fun L : Model 2 →L[ℝ] Model 2 => L u)
    ((hb.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).smul
      (hg.hasFDerivAt.clm_apply (hasFDerivAt_const (J w) x))).fderiv
  convert! h using 1
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.smulRight_apply]

/-- The differential compatibility law has zero scalar curvature wherever a
nonzero transition column is present. This is an integrability consequence of
the actual second derivative, not an assumed curvature identity. -/
theorem transition_rate_closed
    (beta : Model 2 → Model 2 →L[ℝ] ℝ)
    (g : Model 2 → Model 2 →L[ℝ] Model 2) (J : Model 2 → Model 2)
    (x u v w : Model 2) (hb : DifferentiableAt ℝ beta x)
    (hg : ContDiffAt ℝ ∞ g x) (hnz : g x (J w) ≠ 0)
    (hlaw : ∀ᶠ y in 𝓝 x, ∀ r t : Model 2,
      fderiv ℝ g y r t = beta y r • g y (J t)) :
    localNormalCurvature beta x u v = 0 := by
  have hnow := hlaw.self_of_nhds
  have hsecond (r s t : Model 2) :
      fderiv ℝ (fderiv ℝ g) x r s t =
        beta x s • fderiv ℝ g x r (J t) +
          fderiv ℝ beta x r s • g x (J t) := by
    have heq : (fun y => fderiv ℝ g y s t) =ᶠ[𝓝 x]
        (fun y => beta y s • g y (J t)) := hlaw.mono (fun _ hy => hy s t)
    have hd := congrArg (fun L : Model 2 →L[ℝ] Model 2 => L r) heq.fderiv_eq
    rw [second_transition_derivative_apply g x r s t hg,
      transition_rate_derivative_apply beta g J x r s t hb
        (hg.differentiableAt (by simp))] at hd
    exact hd
  have h₁ := hsecond u v w
  have h₂ := hsecond v u w
  rw [hnow u (J w)] at h₁
  rw [hnow v (J w)] at h₂
  have hs : fderiv ℝ (fderiv ℝ g) x u v w =
      fderiv ℝ (fderiv ℝ g) x v u w :=
    congrArg (fun L : Model 2 →L[ℝ] Model 2 => L w)
      ((hg.isSymmSndFDerivAt (by simp)).eq u v)
  have he := h₁.symm.trans (hs.trans h₂)
  have hc : beta x v • (beta x u • g x (J (J w))) =
      beta x u • (beta x v • g x (J (J w))) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [hc] at he
  have hscalar : fderiv ℝ beta x u v = fderiv ℝ beta x v u :=
    smul_left_injective ℝ hnz (add_left_cancel he)
  exact sub_eq_zero.mpr hscalar

theorem pullbackConnection_smoothAt
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (b : Model 2 → Model 2) (x : Model 2)
    (ha : ContDiffAt ℝ ∞ a (b x)) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (pullbackConnection a b) x := by
  exact (ha.comp x hb).clm_comp (hb.fderiv_right (m := ∞) (by simp))

theorem localNormalCurvature_sub
    (a b : Model 2 → Model 2 →L[ℝ] ℝ) (x u v : Model 2)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    localNormalCurvature (fun y => a y - b y) x u v =
      localNormalCurvature a x u v - localNormalCurvature b x u v := by
  change fderiv ℝ (a-b) x u v - fderiv ℝ (a-b) x v u = _
  rw [fderiv_sub ha hb]
  change (fderiv ℝ a x u v - fderiv ℝ b x u v) -
      (fderiv ℝ a x v u - fderiv ℝ b x v u) =
    (fderiv ℝ a x u v - fderiv ℝ a x v u) -
      (fderiv ℝ b x u v - fderiv ℝ b x v u)
  ring

/-- Curvature covariance is derived from the differential transition law.
The law remains a local derivative statement about g; it does not contain
the desired curvature equation. -/
theorem connection_transition_curvature
    (a c : Model 2 → Model 2 →L[ℝ] ℝ) (b : Model 2 → Model 2)
    (g : Model 2 → Model 2 →L[ℝ] Model 2) (J : Model 2 → Model 2)
    (x u v w : Model 2) (ha : ContDiffAt ℝ ∞ a x)
    (hc : ContDiffAt ℝ ∞ c (b x)) (hb : ContDiffAt ℝ ∞ b x)
    (hg : ContDiffAt ℝ ∞ g x) (hnz : g x (J w) ≠ 0)
    (hlaw : ∀ᶠ y in 𝓝 x, ∀ r t : Model 2,
      fderiv ℝ g y r t = (a y r - c (b y) (fderiv ℝ b y r)) • g y (J t)) :
    localNormalCurvature a x u v =
      localNormalCurvature c (b x) (fderiv ℝ b x u) (fderiv ℝ b x v) := by
  have had := ha.differentiableAt (by simp)
  have hpd := (pullbackConnection_smoothAt c b x hc hb).differentiableAt (by simp)
  have h := transition_rate_closed (fun y => a y - pullbackConnection c b y)
    g J x u v w (had.sub hpd) hg hnz hlaw
  rw [localNormalCurvature_sub a (pullbackConnection c b) x u v had hpd] at h
  exact (sub_eq_zero.mp h).trans (pullbackConnection_curvature c b x u v hc hb)

end KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
