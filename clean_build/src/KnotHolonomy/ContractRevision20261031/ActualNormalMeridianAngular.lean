import KnotHolonomy.ContractRevision20261031.NativeNormalMeridianCoordinates
import KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart

/-!
The original coordinate-positive normal circle is mapped into the genuine
completed surface complement. The derivative is the actual manifold
derivative, and the original AngularModelCondition evaluates it to +1.
Both the chart radius and the original cutoff plateau are chosen internally;
nonzero angular evaluation also forces membership in the SAME reduction.
This supplies the angular part of the meridian character calculation. It
does not discard the smooth ambient term, identify the residue with +H,
or assert a numerical holonomy. SOURCE_ONLY until native validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualNormalMeridianAngular
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open NativeNormalMeridianCoordinates

variable {K : Representative} {d : ImmersedDisk K}

/-- The existing actual complement chart on the literal native circle.
The arbitrary value q0 is used only outside the chart source. -/
def actualNormalMeridianCurve (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (q0 : Complement G) (x : Model 2) (r : ℝ) (t : ℝ) : Complement G :=
  actualNormalComplementChart G C q0 (nativeMeridianCoordinates x r t)

theorem actualNormalMeridianCurve_contMDiff
    (G : Completion.Geometry d) (C : AdaptedNormalChart G) (q0 : Complement G)
    (x : Model 2) {r : ℝ} (hr : 0 < r)
    (hsource : ∀ t : ℝ, nativeMeridianCoordinates x r t ∈ C.chart.source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (actualNormalMeridianCurve G C q0 x r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro t
  have hz := (mem_actualNormalComplementChart_source G C q0
    (nativeMeridianCoordinates x r t)).mpr
      ⟨hsource t,(nativeMeridianCoordinates_geometry x hr t).2.2.1⟩
  exact (actualNormalComplementChart_contMDiffAt G C q0 _ hz).comp t
    (nativeMeridianCoordinates_contDiff x r).contMDiff.contMDiffAt

/-- Readback of the genuine tangent before the original angular form is
evaluated. No independently specified tangent or curve realization is used. -/
theorem actualNormalMeridianCurve_mfderiv
    (G : Completion.Geometry d) (C : AdaptedNormalChart G) (q0 : Complement G)
    (x : Model 2) {r : ℝ} (hr : 0 < r)
    (hsource : ∀ t : ℝ, nativeMeridianCoordinates x r t ∈ C.chart.source) (t : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (actualNormalMeridianCurve G C q0 x r) t 1 =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (actualNormalComplementChart G C q0)
        (nativeMeridianCoordinates x r t) (nativeMeridianVelocity r t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hz := (mem_actualNormalComplementChart_source G C q0
    (nativeMeridianCoordinates x r t)).mpr
      ⟨hsource t,(nativeMeridianCoordinates_geometry x hr t).2.2.1⟩
  have he := (actualNormalComplementChart_contMDiffAt G C q0 _ hz).mdifferentiableAt (by simp)
  have hc := nativeMeridianCoordinates_hasDerivAt x r t
  have hv : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model 4) (nativeMeridianCoordinates x r) t 1 =
      nativeMeridianVelocity r t := by
    rw [mfderiv_eq_fderiv,hc.hasFDerivAt.fderiv]
    change (1 : ℝ) • nativeMeridianVelocity r t = nativeMeridianVelocity r t
    exact one_smul ℝ _
  have hd := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp t he hc.differentiableAt.mdifferentiableAt)
  change mfderiv 𝓘(ℝ,ℝ) (𝓡 4)
    ((actualNormalComplementChart G C q0) ∘ nativeMeridianCoordinates x r) t 1 = _
  change mfderiv 𝓘(ℝ,ℝ) (𝓡 4)
      ((actualNormalComplementChart G C q0) ∘ nativeMeridianCoordinates x r) t 1 =
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (actualNormalComplementChart G C q0)
      (nativeMeridianCoordinates x r t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model 4) (nativeMeridianCoordinates x r) t 1) at hd
  rw [hv] at hd
  exact hd

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

include hS in
/-- The actual positive circle has angular value +1. Its nonzero value
also proves that this same point lies in the original reduction neighborhood. -/
theorem actualNormalMeridianCurve_angular
    (p : Completion.Surface d) (q0 : Complement S.completion) (x : Model 2)
    {r : ℝ} (hr : 0 < r)
    (hsource : ∀ t : ℝ,
      nativeMeridianCoordinates x r t ∈ (S.metricData.normalCharts p).chart.source)
    (hcut : S.cutoff r = 1) (t : ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    S.angularForm (actualNormalMeridianCurve S.completion (S.metricData.normalCharts p) q0 x r t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4)
          (actualNormalMeridianCurve S.completion (S.metricData.normalCharts p) q0 x r) t 1) = 1 ∧
      (actualNormalMeridianCurve S.completion (S.metricData.normalCharts p) q0 x r t).val ∈
        S.normalReduction.neighborhood := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := S.metricData.normalCharts p
  let z := nativeMeridianCoordinates x r t
  have hgeo := nativeMeridianCoordinates_geometry x hr t
  have hn : ¬ (z 2 = 0 ∧ z 3 = 0) := hgeo.2.2.1
  have hz := (mem_actualNormalComplementChart_source S.completion C q0 z).mpr
    ⟨hsource t,hn⟩
  have hangle : S.angularForm (actualNormalMeridianCurve S.completion C q0 x r t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 4)
        (actualNormalMeridianCurve S.completion C q0 x r) t 1) = 1 := by
    rw [actualNormalMeridianCurve_mfderiv S.completion C q0 x hr hsource t,
      actualNormalComplementChart_mfderiv S.completion C q0 z hz]
    change S.angularForm (actualNormalComplementChart S.completion C q0 z)
      (inclusionDerivativeInverse S.completion (actualNormalComplementChart S.completion C q0 z)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z (nativeMeridianVelocity r t))) = 1
    rw [actualNormalComplementChart_point S.completion C q0 z (hsource t) hn]
    change S.angularForm (normalChartPoint S.completion C z (hsource t) hn)
      (normalChartVector S.completion C z (hsource t) hn (nativeMeridianVelocity r t)) = 1
    have ha := hS.angular.2.2.2.2.2 p z (hsource t) hn (nativeMeridianVelocity r t)
    simpa only [z,hgeo.1,hcut,hgeo.2.1,hgeo.2.2.2.1,map_zero,add_zero,mul_one,
      one_mul] using ha
  refine ⟨hangle,?_⟩
  by_contra hout
  have hz0 := congrArg (fun L => L
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 4)
      (actualNormalMeridianCurve S.completion C q0 x r) t 1))
        (hS.angular.2.2.2.2.1
          (actualNormalMeridianCurve S.completion C q0 x r t) hout)
  rw [hangle,ContinuousLinearMap.zero_apply] at hz0
  exact one_ne_zero hz0

include hS in
/-- Every actual surface point has the original small positive normal circles.
Their source membership, smoothness, angular value, and reduction membership
are supplied from GeometryConditions, with the radius chosen before r and t. -/
theorem exists_actualNormalMeridian_angular (p : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      ∃ gamma : ℝ → Complement S.completion,
        ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma ∧
        (∀ t : ℝ, (gamma t).val = C.chart (nativeMeridianCoordinates x r t)) ∧
        ∀ t : ℝ,
          S.angularForm (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) = 1 ∧
          (gamma t).val ∈ S.normalReduction.neighborhood := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := S.metricData.normalCharts p
  let z := C.chart.symm (Completion.surfaceMap d p)
  let x := baseCoordinates z
  have hp : Completion.surfaceMap d p ∈ C.chart.target := hS.metric.2.1.1 p
  have hz : z ∈ C.chart.source := C.chart.map_target hp
  have hn : z 2 = 0 ∧ z 3 = 0 := (C.surface_iff z hz).mp (by
    rw [show C.chart z = Completion.surfaceMap d p from C.chart.right_inv hp]
    exact ⟨p,rfl⟩)
  have haxis : axisCoordinates x = z := by
    ext i
    fin_cases i <;> simp [x,baseCoordinates,axisCoordinates,EuclideanSpace.basisFun_apply,
      hn.1,hn.2]
  have hx : axisCoordinates x ∈ C.chart.source := haxis.symm ▸ hz
  obtain ⟨R0,hR0,hsource⟩ := exists_nativeMeridian_chart_radius S.completion C x hx
  obtain ⟨R1,hR1,hplateau⟩ := hS.angular.2.2.1
  refine ⟨min R0 R1,lt_min hR0 hR1,?_⟩
  intro r hr hrR
  have hrs : r < R0 := hrR.trans_le (min_le_left _ _)
  have hcut : S.cutoff r = 1 := hplateau r hr.le
    (hrR.le.trans (min_le_right _ _))
  have hsrc : ∀ t : ℝ, nativeMeridianCoordinates x r t ∈ C.chart.source :=
    hsource r hr hrs
  let q0 : Complement S.completion := normalChartPoint S.completion C
    (nativeMeridianCoordinates x r 0) (hsrc 0)
      (nativeMeridianCoordinates_geometry x hr 0).2.2.1
  let gamma := actualNormalMeridianCurve S.completion C q0 x r
  refine ⟨gamma,actualNormalMeridianCurve_contMDiff S.completion C q0 x hr hsrc,?_,?_⟩
  · intro t
    exact actualNormalComplementChart_val S.completion C q0 _
      ((mem_actualNormalComplementChart_source S.completion C q0 _).mpr
        ⟨hsrc t,(nativeMeridianCoordinates_geometry x hr t).2.2.1⟩)
  · intro t
    exact actualNormalMeridianCurve_angular S hS p q0 x hr hsrc hcut t

#print axioms actualNormalMeridianCurve_contMDiff
#print axioms actualNormalMeridianCurve_mfderiv
#print axioms actualNormalMeridianCurve_angular
#print axioms exists_actualNormalMeridian_angular
end KnotHolonomy.ContractRevision20261031.ActualNormalMeridianAngular
end
