import KnotHolonomy.ContractRevision20261031.ActualNormalEndResidueEigenvalue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
The first-column sign of the SAME actual residue gives a uniform scalar
connection estimate on the original coordinate-positive normal circles,
projected through the genuine original end map. Original tangent-bundle
smoothness internally supplies continuity and integrability. The retained
physical scalar periods consequently approach -2*pi*omega*sign.

The geometry, curve and period all remain original. No assertion that an
arbitrary radius period already equals the limit, or that these loops
already equal a separately chosen positive meridian, is made here. Those
homotopy/period-identification steps remain explicit. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDGeometry ASDNormalConventions
open EndpointIndexContracts
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm
open NativeNormalMeridianCoordinates ActualNormalMeridianRegularBound
open ActualBoundaryNormalEndPotential ActualNormalMeridianEndBound ActualNormalEndResidueContinuity
open ActualAbelianBoundaryScalarConnection FixedScalarResidueColumn ActualNormalEndResidueEigenvalue

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def actualBoundaryCurveScalarIntegrand (side : Bool)
    (beta : ℝ → KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (t : ℝ) : ℝ :=
  matrixDiagonalImag ((S.boundary side).val (beta t)
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) beta t 1))

def actualBoundaryCurveScalarPeriod (side : Bool)
    (beta : ℝ → KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side)) : ℝ :=
  ∫ t in (0 : ℝ)..(2*Real.pi), actualBoundaryCurveScalarIntegrand S side beta t

/-- The original tangent-bundle regularity supplies the scalar integrand
along any actually constructed smooth curve, without a phase selection. -/
theorem actualBoundaryCurveScalarIntegrand_continuous (side : Bool)
    (beta : ℝ → KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (hbeta : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ beta) :
    Continuous (actualBoundaryCurveScalarIntegrand S side beta) := by
  let unitSection : ℝ → TangentBundle 𝓘(ℝ,ℝ) ℝ := fun t => ⟨t,(1 : ℝ)⟩
  have hu : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞ unitSection := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    change ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ))
    exact contDiff_const
  have ht := hbeta.contMDiff_tangentMap (m := ∞) (by simp)
  have ha := (S.boundary side).property.2.comp (ht.comp hu)
  exact matrixDiagonalImag.continuous.comp ha.continuous

/-- The finite-interval scalar estimate keeps the exact 2*pi factor and
its sign; no limiting-period value is inserted as a hypothesis. -/
theorem actualBoundaryCurveScalarPeriod_bound (side : Bool)
    (beta : ℝ → KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (hbeta : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ beta) (sign epsilon : ℝ)
    (hbound : ∀ t : ℝ, |actualBoundaryCurveScalarIntegrand S side beta t+omega*sign| ≤ epsilon) :
    |actualBoundaryCurveScalarPeriod S side beta+(2*Real.pi)*(omega*sign)| ≤
      (2*Real.pi)*epsilon := by
  have hi : IntervalIntegrable (actualBoundaryCurveScalarIntegrand S side beta)
      volume 0 (2*Real.pi) :=
    (actualBoundaryCurveScalarIntegrand_continuous S side beta hbeta).intervalIntegrable
      0 (2*Real.pi)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2*Real.pi) (C := epsilon)
    (f := fun t => actualBoundaryCurveScalarIntegrand S side beta t+omega*sign)
    (fun t _ => by simpa only [Real.norm_eq_abs] using hbound t)
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const] at hb
  simpa only [actualBoundaryCurveScalarPeriod,Real.norm_eq_abs,sub_zero,smul_eq_mul,
    abs_of_pos Real.two_pi_pos,mul_comm epsilon (2*Real.pi)] using hb

theorem scalar_firstColumn (hAb : AbelianBoundary S) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (X : TangentSpace (𝓡 3) p) :
    WithLp.toLp 2 (fun i => ∑ j : Fin 2, ((S.boundary side).val p X) i j * firstUnit j) =
      diagonalColumn (matrixDiagonalImag ((S.boundary side).val p X)) := by
  exact ActualNormalEndResidueEigenvalue.boundary_firstColumn S hAb side p X

variable (hS : S.GeometryConditions)
include hS in
/-- Internal original normal/end curves and same residue sign. The sign
is chosen before epsilon/radius/angle; the scalar error is uniform in angle
and the actual physical period has its exact finite-interval bound. -/
theorem exists_actualNormalMeridian_scalar_period_limit
    (hAb : AbelianBoundary S) (side : Bool) (s : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let p := originalEndSurfaceAtTwo (d := d) side s
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ sign : ℝ, (sign=1 ∨ sign= -1) ∧
      ∀ epsilon : ℝ, 0 < epsilon → ∃ radius : ℝ, 0 < radius ∧
        ∀ r : ℝ, 0 < r → r < radius →
          ∃ (gamma : ℝ → Complement S.completion) (anchor : physicalEndOpen S.completion side),
            (∀ t : ℝ, (gamma t).val=C.chart (nativeMeridianCoordinates x r t)) ∧
            let beta : ℝ → KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) :=
              fun t => endBoundary S.completion side anchor (gamma t)
            ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ beta ∧
            (∀ t : ℝ, |actualBoundaryCurveScalarIntegrand S side beta t+omega*sign| < epsilon) ∧
            |actualBoundaryCurveScalarPeriod S side beta+(2*Real.pi)*(omega*sign)| ≤
              (2*Real.pi)*epsilon := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := originalEndSurfaceAtTwo (d := d) side s
  let C := S.metricData.normalCharts p
  let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
  let q : S.normalReduction.neighborhood :=
    ⟨Completion.surfaceMap d p,S.normalReduction.contains_surface ⟨p,rfl⟩⟩
  let v0 := originalAmbientEndResidueColumn S.completion S.bundle S.normalReduction side q firstUnit
  obtain ⟨sign,hsign,haxis⟩ := actualNormalEndResidue_firstColumn_sign S hS hAb side s
  refine ⟨sign,hsign,?_⟩
  intro epsilon hepsilon
  obtain ⟨Rg,hRg,hgeometry⟩ := exists_actualNormalEndMeridian_geometry S hS side s
  obtain ⟨Rb,hRb,B0,hB0,hregularBound⟩ :=
    actualBoundaryNormalMeridian_regular_bound S hS side s firstUnit
  let delta := epsilon/(2*(|omega|+1))
  have hd : 0 < delta := div_pos hepsilon (by positivity)
  have hdelta : (2*(|omega|+1))*delta=epsilon := by
    have hden : 2*(|omega|+1) ≠ 0 := ne_of_gt (by positivity)
    dsimp [delta]
    field_simp [hden]
  have hwd : |omega| * delta < epsilon/2 := by nlinarith
  obtain ⟨Rc,hRc,hclose⟩ :=
    actualBoundaryNormalResidue_uniform_axis_limit S hS side s firstUnit delta hd
  let radius := min Rg (min Rb (min Rc (epsilon/(2*(B0+1)))))
  have hradius : 0 < radius :=
    lt_min hRg (lt_min hRb (lt_min hRc (div_pos hepsilon (by positivity))))
  refine ⟨radius,hradius,?_⟩
  intro r hr hrr
  have hrg : r < Rg := hrr.trans_le (min_le_left _ _)
  have hrb : r < Rb := (hrr.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hrc : r < Rc := ((hrr.trans_le (min_le_right _ _)).trans_le
    (min_le_right _ _)).trans_le (min_le_left _ _)
  have hre : r < epsilon/(2*(B0+1)) := ((hrr.trans_le (min_le_right _ _)).trans_le
    (min_le_right _ _)).trans_le (min_le_right _ _)
  have hbr : B0*r < epsilon/2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*(B0+1))).mp hre
    nlinarith
  obtain ⟨gamma,hgamma,hval,hderiv,hgeometry⟩ := hgeometry r hr hrg
  let anchor : physicalEndOpen S.completion side := ⟨gamma 0,(hgeometry 0).1⟩
  let beta : ℝ → KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) :=
    fun t => endBoundary S.completion side anchor (gamma t)
  have hbeta : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ beta := by
    intro t
    exact (endBoundary_contMDiffAt S.completion side anchor (gamma t) (hgeometry t).1).comp t
      (hgamma t)
  have hscalar (t : ℝ) : |actualBoundaryCurveScalarIntegrand S side beta t+omega*sign| < epsilon := by
    have he := hgeometry t
    let qt : S.normalReduction.neighborhood := ⟨(gamma t).val,he.2.2.2⟩
    let v := originalAmbientEndResidueColumn S.completion S.bundle S.normalReduction side qt firstUnit
    have hframe := originalAmbientEndFrame_mem S.completion S.bundle side (gamma t) he.1
    have hcl : ‖v-v0‖ < delta := by
      have hc := hclose r hr hrc t
      rw [← hval t,originalAmbientEndResidueTotalColumn_apply S.completion S.bundle
        S.normalReduction side qt hframe firstUnit] at hc
      exact hc
    have h := actualBoundaryNormalEnd_potential_readback S hS side anchor (gamma t)
      he.1 he.2.1 he.2.2.2 (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) firstUnit
    have hregular : actualAmbientChartPotential S.completion S.bundle
        (originalAmbientEndFrame S.completion S.bundle side) S.ambientReference (gamma t).val
          firstUnit (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement S.completion → Ambient d)
            (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1)) =
        actualAmbientParameterColumn S.completion S.bundle
          (originalAmbientEndFrame S.completion S.bundle side) S.ambientReference C.chart firstUnit
            (nativeMeridianCoordinates x r t) (nativeMeridianVelocity r t) := by
      rw [hderiv t,hval t]
      rfl
    simp only [he.2.2.1,mul_one,hregular] at h
    have hbetaDer := mfderiv_comp t
      ((endBoundary_contMDiffAt S.completion side anchor (gamma t) he.1).mdifferentiableAt (by simp))
      ((hgamma t).mdifferentiableAt (by simp))
    have hact : WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        ((S.boundary side).val (endBoundary S.completion side anchor (gamma t))
          (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma t)
            (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1))) i j * firstUnit j) =
        diagonalColumn (actualBoundaryCurveScalarIntegrand S side beta t) := by
      calc
        _ = WithLp.toLp 2 (fun i => ∑ j : Fin 2,
            ((S.boundary side).val (beta t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) beta t 1)) i j * firstUnit j) := by
          rw [show mfderiv 𝓘(ℝ,ℝ) (𝓡 3) beta t =
              (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma t)).comp
                (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t) from hbetaDer]
          rfl
        _ = diagonalColumn (actualBoundaryCurveScalarIntegrand S side beta t) :=
          scalar_firstColumn S hAb side (beta t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) beta t 1)
    have herr : ‖diagonalColumn (actualBoundaryCurveScalarIntegrand S side beta t)+omega • v‖ ≤ B0*r := by
      rw [← hact,h,sub_add_cancel]
      exact hregularBound r hr hrb t
    have hb := diagonalColumn_axis_transfer_bound
      (actualBoundaryCurveScalarIntegrand S side beta t) omega sign v v0 haxis
    have hw : |omega| * ‖v-v0‖ ≤ |omega| * delta :=
      mul_le_mul_of_nonneg_left hcl.le (abs_nonneg omega)
    linarith
  refine ⟨gamma,anchor,hval,hbeta,hscalar,?_⟩
  exact actualBoundaryCurveScalarPeriod_bound S side beta hbeta sign epsilon (fun t => (hscalar t).le)

#print axioms actualBoundaryCurveScalarIntegrand_continuous
#print axioms actualBoundaryCurveScalarPeriod_bound
#print axioms scalar_firstColumn
#print axioms exists_actualNormalMeridian_scalar_period_limit
end KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
end
