import KnotHolonomy.ProofExecution20261113.OriginalMetricFrameAndTheChartHaveOneActualSignedDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameChartSignReadsEveryPhysicalHodgeProjection

universe u

open private axis physical_volume_coefficient_in_actual_axes
  native_ambient_inclusion_orientation_ne_zero hodge_in_physical_axes physical_hodge_coeff_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

-- Only the chart orientation is continuous.  The metric frame and its
-- determinant enter through their pointwise signed-density identity.
private theorem sign_fixed_on_ball
    {U : Set (Model 4)} (hU : IsOpen U)
    (o σ : Model 4 → ℝ) (hc : ContinuousOn o U)
    (hn : ∀ w ∈ U, o w ≠ 0)
    (hs : ∀ w ∈ U, σ w = if 0 < o w then 1 else -1)
    (x : Model 4) (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U ∧
      ∀ w ∈ Metric.closedBall x r, σ w = σ x := by
  have ho : ContinuousAt o x := (hc x hx).continuousAt (hU.mem_nhds hx)
  have hsame : ∀ᶠ w in 𝓝 x, σ w = σ x := by
    rcases lt_or_gt_of_ne (hn x hx) with hneg | hpos
    · have hev : ∀ᶠ w in 𝓝 x, o w < 0 := ho.eventually (Iio_mem_nhds hneg)
      filter_upwards [hU.mem_nhds hx, hev] with w hw hlt
      rw [hs w hw, hs x hx, ite_eq_right (not_lt.mpr hlt.le), ite_eq_right (not_lt.mpr hneg.le)]
    · have hev : ∀ᶠ w in 𝓝 x, 0 < o w := ho.eventually (Ioi_mem_nhds hpos)
      filter_upwards [hU.mem_nhds hx, hev] with w hw hlt
      rw [hs w hw, hs x hx, ite_eq_left hlt, ite_eq_left hpos]
  have hnear : U ∩ {w | σ w = σ x} ∈ 𝓝 x := inter_mem (hU.mem_nhds hx) hsame
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  exact ⟨r, hr, fun _ hw => (hsub hw).1, fun _ hw => (hsub hw).2⟩

-- Work at one point, so no smooth choice of an oriented basis is needed.
-- The determinant formula and the six coordinates use the very same
-- equivalence from model space to the tangent space.
private theorem physical_read_of_frame
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (D : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q)
      (e : Fin 4 → TangentSpace (𝓡 4) q)
      (A : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ),
      (∀ i, e i = D (axis i)) →
      (fun i j => g.tensor q (e i) (e j)) = A →
      A.PosDef →
      s = (if 0 < ASDGeometry.orientationForm G q e then 1 else -1) →
      ∀ (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (l : Fin 6),
        ASDGeometry.hodgeAt G g q T ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)] =
          s * ∑ k, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l k *
            T ![e (ASDGeometry.pairFirst k), e (ASDGeometry.pairSecond k)] := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D e A s he hG hpos hs T l
  let V := fun i => D (axis i)
  let B : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (V i) (V j)
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (ASDGeometry.tangentCoordinates G q (V j)).ofLp i
  have heV : e = V := funext he
  have hBA : B = A := by
    rw [heV] at hG
    exact hG
  have hB : B.PosDef := hBA.symm ▸ hpos
  have hv : ASDGeometry.volumeCoefficient G g q * C.det =
      (if 0 < ASDGeometry.orientationForm G q V then (1 : ℝ) else -1) * Real.sqrt B.det :=
    physical_volume_coefficient_in_actual_axes G g q D hB
      (native_ambient_inclusion_orientation_ne_zero G q)
  have hvol : ASDGeometry.volumeCoefficient G g q * C.det = s * Real.sqrt B.det := by
    rw [hs, heV]
    exact hv
  have hread := hodge_in_physical_axes G g q D T hB s hvol l
  change ASDGeometry.hodgeAt G g q T ![V (ASDGeometry.pairFirst l), V (ASDGeometry.pairSecond l)] =
    s • ∑ k, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient B l k •
      T ![V (ASDGeometry.pairFirst k), V (ASDGeometry.pairSecond k)] at hread
  rw [heV, ← hBA]
  simpa only [smul_eq_mul] using hread

-- The closed-ball restriction used later is a restriction of the readout,
-- not of the germ used to differentiate the inverse chart.
private theorem target_derivative_axes
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (p : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let c := extChartAt (𝓡 4) p
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ w ∈ c.target,
      (∀ i, mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w (b i) = chartFrame p w i) ∧
      ∃ D : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (c.symm w),
        ∀ i, chartFrame p w i = D (axis i) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro c b w hw
  have hU : IsOpen c.target := isOpen_extChartAt_target p
  have hfull (i : Fin 4) :
      mfderiv (𝓡 4) (𝓡 4) c.symm w (b i) = chartFrame p w i := by
    rfl
  constructor
  · intro i
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hw)]
    exact hfull i
  · have hi : (mfderiv (𝓡 4) (𝓡 4) c.symm w).IsInvertible := by
      have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := p) hw
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using h
    obtain ⟨D, hD⟩ := hi
    refine ⟨D, ?_⟩
    intro i
    have hb : b i = axis i := by
      simp only [b, axis, EuclideanSpace.basisFun_apply]
    rw [← hfull i, hb]
    exact (DFunLike.congr_fun hD _).symm

private theorem chart_coefficients
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (p : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let c := extChartAt (𝓡 4) p
    let A := ASDGeometry.chartMetricGram G g p
    (∀ w ∈ c.target, (A w).PosDef) ∧
      ∀ l k, ContDiffOn ℝ ∞
        (fun w => FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (A w) l k)
        c.target := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro c A
  have hA : ContDiffOn ℝ ∞ A c.target := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact g.coefficients_smooth p i j
  have hpos (w : Model 4) (hw : w ∈ c.target) : (A w).PosDef :=
    ChartLeviCivita.chartMetric_posDef g p w hw
  exact ⟨hpos, fun l k => physical_hodge_coeff_smooth hA hpos l k⟩

theorem the_same_chart_sign_reads_every_physical_hodge_projection :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let frame := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (frame (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let A := ASDGeometry.chartMetricGram G g p;
    let σ := fun w => (ε (c.symm w) * ρ w) * Matrix.det (mat (F w));
    let E := fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let u := ASDGeometry.pairFirst;
    let v := ASDGeometry.pairSecond;
    let H := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
    let e := fun w i => chartFrame p w i;
    (∀ w ∈ c.target, (σ w = 1 ∨ σ w = -1) ∧
      (∀ i, E w (b i) = e w i) ∧
      ∀ T : TangentSpace (𝓡 4) (c.symm w) [⋀^Fin 2]→L[ℝ] ℝ, ∀ l : Fin 6,
        ASDGeometry.hodgeAt G g (c.symm w) T ![e w (u l), e w (v l)] =
          σ w * ∑ k, H (A w) l k * T ![e w (u k), e w (v k)]) ∧
    (∀ l k, ContDiffOn ℝ ∞ (fun w => H (A w) l k) c.target) ∧
    ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ c.target ∧
      ∀ w ∈ Metric.closedBall x r, σ w = σ x := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g ε frame hFrames p c j F mat ρ b A σ E u v H e
  let o := fun w => ASDGeometry.orientationForm G (c.symm w) (e w)
  obtain ⟨hc, hdensity⟩ :=
    OriginalMetricFrameAndTheChartHaveOneActualSignedDensity.metric_frame_and_the_chart_have_one_actual_signed_density
      S hFrames p
  have hsign (w : Model 4) (hw : w ∈ c.target) :
      σ w = if 0 < o w then 1 else -1 := by
    change (ε (c.symm w) * ρ w) * Matrix.det (mat (F w)) = _
    rw [mul_assoc]
    exact (hdensity w hw).2.2.1
  have hn (w : Model 4) (hw : w ∈ c.target) : o w ≠ 0 := (hdensity w hw).2.2.2
  obtain ⟨hpos, hcoeff⟩ := chart_coefficients G g p
  refine ⟨?_, hcoeff, sign_fixed_on_ball (isOpen_extChartAt_target (I := 𝓡 4) p) o σ hc hn hsign⟩
  intro w hw
  obtain ⟨haxes, D, hD⟩ := target_derivative_axes G p w hw
  have hunit : σ w = 1 ∨ σ w = -1 := by
    rw [hsign w hw]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨hunit, haxes, ?_⟩
  exact physical_read_of_frame G g (c.symm w) D (e w) (A w) (σ w)
    hD rfl (hpos w hw) (hsign w hw)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let frame := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (frame (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let A := ASDGeometry.chartMetricGram G g p;
    let σ := fun w => (ε (c.symm w) * ρ w) * Matrix.det (mat (F w));
    let E := fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let u := ASDGeometry.pairFirst;
    let v := ASDGeometry.pairSecond;
    let H := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
    let e := fun w i => chartFrame p w i;
    (∀ w ∈ c.target, (σ w = 1 ∨ σ w = -1) ∧
      (∀ i, E w (b i) = e w i) ∧
      ∀ T : TangentSpace (𝓡 4) (c.symm w) [⋀^Fin 2]→L[ℝ] ℝ, ∀ l : Fin 6,
        ASDGeometry.hodgeAt G g (c.symm w) T ![e w (u l), e w (v l)] =
          σ w * ∑ k, H (A w) l k * T ![e w (u k), e w (v k)]) ∧
    (∀ l k, ContDiffOn ℝ ∞ (fun w => H (A w) l k) c.target) ∧
    ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ c.target ∧
      ∀ w ∈ Metric.closedBall x r, σ w = σ x := the_same_chart_sign_reads_every_physical_hodge_projection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameChartSignReadsEveryPhysicalHodgeProjection
