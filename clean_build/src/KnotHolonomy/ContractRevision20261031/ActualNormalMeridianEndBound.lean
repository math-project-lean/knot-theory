import KnotHolonomy.ContractRevision20261031.ActualBoundaryNormalEndPotential
import KnotHolonomy.ContractRevision20261031.ActualNormalMeridianAngular

/-!
One actual small-circle comparison on the original end. Source membership,
original cutoff plateau, the same end with time>1, and original reduction
membership are supplied internally. The genuine manifold derivative of
the coordinate-positive circle is retained. Comparing the original end
matrix with its genuine residue leaves precisely the already bounded
ambient potential, hence a common O(r) error for all angles.

No numerical residue, positive-generator identification, or holonomy
value is assumed. SOURCE_ONLY until native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualNormalMeridianEndBound
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeNormalComplementChart NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm
open NativeNormalMeridianCoordinates ActualNormalMeridianAngular
open ActualNormalMeridianRegularBound ActualBoundaryNormalEndPotential

variable {K : Representative} {d : ImmersedDisk K}

theorem nativeMeridian_mem_open
    (G : Geometry d) (C : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (U : Set (Ambient d)) (hU : IsOpen U) (haxis : C.chart (axisCoordinates x) ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R → ∀ t : ℝ,
      C.chart (nativeMeridianCoordinates x r t) ∈ U := by
  have hn : C.chart ⁻¹' U ∈ 𝓝 (axisCoordinates x) :=
    (C.chart.continuousAt hx).preimage_mem_nhds (hU.mem_nhds haxis)
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨R,hR,?_⟩
  intro r hr hrR t
  apply hball
  rw [Metric.mem_ball,dist_eq_norm,(nativeMeridianCoordinates_geometry x hr t).2.2.2.2.1]
  exact hrR

/-- Forward inclusion cancels the original complement derivative inverse;
the result is the SAME ambient normal-chart velocity. -/
theorem actualNormalMeridianCurve_ambient_mfderiv
    (G : Geometry d) (C : AdaptedNormalChart G) (q0 : Complement G)
    (x : Model 2) {r : ℝ} (hr : 0 < r)
    (hsource : ∀ t : ℝ, nativeMeridianCoordinates x r t ∈ C.chart.source) (t : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d)
      (actualNormalMeridianCurve G C q0 x r t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (actualNormalMeridianCurve G C q0 x r) t 1) =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart
        (nativeMeridianCoordinates x r t) (nativeMeridianVelocity r t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hz := (mem_actualNormalComplementChart_source G C q0 _).mpr
    ⟨hsource t,(nativeMeridianCoordinates_geometry x hr t).2.2.1⟩
  rw [actualNormalMeridianCurve_mfderiv G C q0 x hr hsource t,
    actualNormalComplementChart_mfderiv G C q0 _ hz]
  change (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d)
      (actualNormalComplementChart G C q0 (nativeMeridianCoordinates x r t)))
      (inclusionDerivativeInverse G
        (actualNormalComplementChart G C q0 (nativeMeridianCoordinates x r t))
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart
          (nativeMeridianCoordinates x r t) (nativeMeridianVelocity r t))) = _
  exact (actualComplement_inclusion_isInvertible G
    (actualNormalComplementChart G C q0 (nativeMeridianCoordinates x r t))).self_apply_inverse _

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

include hS in
/-- All required geometric restrictions are internal, at the original end
surface point with actual time2. Radius precedes the angular parameter. -/
theorem exists_actualNormalEndMeridian_geometry (side : Bool) (s : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let p := originalEndSurfaceAtTwo (d := d) side s
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      ∃ gamma : ℝ → Complement S.completion,
        ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma ∧
        (∀ t : ℝ, (gamma t).val = C.chart (nativeMeridianCoordinates x r t)) ∧
        (∀ t : ℝ,
          mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement S.completion → Ambient d)
            (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) =
              mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart
                (nativeMeridianCoordinates x r t) (nativeMeridianVelocity r t)) ∧
        ∀ t : ℝ,
          (gamma t).val ∈ actualEndOpen S.completion side ∧
          1 < actualAttachedTime d (gamma t).val ∧
          S.angularForm (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) = 1 ∧
          (gamma t).val ∈ S.normalReduction.neighborhood := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := originalEndSurfaceAtTwo (d := d) side s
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
  have hp2 : p = actualOpenSurfaceEnd d side (s,⟨2,by change (0 : ℝ) < 2; norm_num⟩) := by
    cases side <;> rfl
  let U : Set (Ambient d) :=
    (actualEndOpen S.completion side : Set (Ambient d)) ∩ {q | 1 < actualAttachedTime d q}
  have hU : IsOpen U := (actualEndOpen S.completion side).isOpen.inter
    (isOpen_lt continuous_const (actualAttachedTime_continuous d))
  have haxisU : C.chart (axisCoordinates x) ∈ U := by
    rw [haxis,show C.chart z = Completion.surfaceMap d p from C.chart.right_inv hp]
    constructor
    · rw [hp2,actualOpenSurfaceEnd_ambient]
      exact ⟨((if side then K s else unknotRepresentative s),
        ⟨2,by change (0 : ℝ) < 2; norm_num⟩),rfl⟩
    · change 1 < actualAttachedTime d (Completion.surfaceMap d p)
      simpa only [hp2,actualAttachedTime_openSurfaceEnd] using (by norm_num : (1 : ℝ) < 2)
  obtain ⟨R0,hR0,hsource⟩ := exists_nativeMeridian_chart_radius S.completion C x hx
  obtain ⟨R1,hR1,hplateau⟩ := hS.angular.2.2.1
  obtain ⟨R2,hR2,hend⟩ := nativeMeridian_mem_open S.completion C x hx U hU haxisU
  refine ⟨min R0 (min R1 R2),lt_min hR0 (lt_min hR1 hR2),?_⟩
  intro r hr hrR
  have hrs : r < R0 := hrR.trans_le (min_le_left _ _)
  have hr1 : r < R1 := (hrR.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hr2 : r < R2 := (hrR.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hsrc : ∀ t : ℝ, nativeMeridianCoordinates x r t ∈ C.chart.source :=
    hsource r hr hrs
  have hcut : S.cutoff r = 1 := hplateau r hr.le hr1.le
  let q0 : Complement S.completion := normalChartPoint S.completion C
    (nativeMeridianCoordinates x r 0) (hsrc 0)
      (nativeMeridianCoordinates_geometry x hr 0).2.2.1
  let gamma := actualNormalMeridianCurve S.completion C q0 x r
  have hval (t : ℝ) : (gamma t).val = C.chart (nativeMeridianCoordinates x r t) :=
    actualNormalComplementChart_val S.completion C q0 _
      ((mem_actualNormalComplementChart_source S.completion C q0 _).mpr
        ⟨hsrc t,(nativeMeridianCoordinates_geometry x hr t).2.2.1⟩)
  refine ⟨gamma,actualNormalMeridianCurve_contMDiff S.completion C q0 x hr hsrc,
    hval,actualNormalMeridianCurve_ambient_mfderiv S.completion C q0 x hr hsrc,?_⟩
  intro t
  have he : (gamma t).val ∈ U := by rw [hval]; exact hend r hr hr2 t
  have ha := actualNormalMeridianCurve_angular S hS p q0 x hr hsrc hcut t
  exact ⟨he.1,he.2,ha.1,ha.2⟩

include hS in
/-- Original boundary matrix plus omega times its original residue has a
common O(r) bound on every angle. The actual circle and end anchor are
supplied here; the residue and original physical frame are unchanged. -/
theorem exists_actualBoundaryNormalMeridian_residue_error
    (side : Bool) (s : Circle) (v : SU2Model) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let p := originalEndSurfaceAtTwo (d := d) side s
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ R B0 : ℝ, 0 < R ∧ 0 < B0 ∧ ∀ r : ℝ, 0 < r → r < R →
      ∃ (gamma : ℝ → Complement S.completion) (anchor : physicalEndOpen S.completion side),
        ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma ∧
        (∀ t : ℝ, (gamma t).val = C.chart (nativeMeridianCoordinates x r t)) ∧
        ∀ t : ℝ, ∃ hN : (gamma t).val ∈ S.normalReduction.neighborhood,
          ‖WithLp.toLp 2 (fun i => ∑ j : Fin 2,
            ((S.boundary side).val (endBoundary S.completion side anchor (gamma t))
              (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma t)
                (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1))) i j * v j) +
            omega • originalAmbientEndResidueColumn S.completion S.bundle
              S.normalReduction side ⟨(gamma t).val,hN⟩ v‖ ≤ B0*r := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := originalEndSurfaceAtTwo (d := d) side s
  let C := S.metricData.normalCharts p
  let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
  obtain ⟨Rg,hRg,hgeometry⟩ := exists_actualNormalEndMeridian_geometry S hS side s
  obtain ⟨Rb,hRb,B0,hB0,hbound⟩ := actualBoundaryNormalMeridian_regular_bound S hS side s v
  refine ⟨min Rg Rb,B0,lt_min hRg hRb,hB0,?_⟩
  intro r hr hrR
  obtain ⟨gamma,hgamma,hval,hderiv,hgeometry⟩ :=
    hgeometry r hr (hrR.trans_le (min_le_left _ _))
  let anchor : physicalEndOpen S.completion side := ⟨gamma 0,(hgeometry 0).1⟩
  refine ⟨gamma,anchor,hgamma,hval,?_⟩
  intro t
  have he := hgeometry t
  refine ⟨he.2.2.2,?_⟩
  have h := actualBoundaryNormalEnd_potential_readback S hS side anchor
    (gamma t) he.1 he.2.1 he.2.2.2 (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) v
  have hregular : actualAmbientChartPotential S.completion S.bundle
      (originalAmbientEndFrame S.completion S.bundle side) S.ambientReference (gamma t).val v
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement S.completion → Ambient d)
          (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1)) =
      actualAmbientParameterColumn S.completion S.bundle
        (originalAmbientEndFrame S.completion S.bundle side) S.ambientReference C.chart v
          (nativeMeridianCoordinates x r t) (nativeMeridianVelocity r t) := by
    rw [hderiv t,hval t]
    rfl
  simp only [he.2.2.1,mul_one,hregular] at h
  rw [h,sub_add_cancel]
  exact hbound r hr (hrR.trans_le (min_le_right _ _)) t

#print axioms nativeMeridian_mem_open
#print axioms actualNormalMeridianCurve_ambient_mfderiv
#print axioms exists_actualNormalEndMeridian_geometry
#print axioms exists_actualBoundaryNormalMeridian_residue_error
end KnotHolonomy.ContractRevision20261031.ActualNormalMeridianEndBound
end
