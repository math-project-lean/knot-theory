import KnotHolonomy.ContractRevision20261031.ActualNormalMeridianExactPeriod

/-! The original ReductionEndCondition, at its original downstream
quantifier position, fixes the actual retained end-frame first column.
The reviewed scalar-limit and fixed-cylinder proofs are reused with that
literal column. No Weyl change, chosen sign, new reduction, or new period
assumption is introduced. The circle is the original coordinate-positive
normal circle; its oriented cap-meridian comparison remains separate.
This module alone supplies neither a cap gauge nor the full-axis
cap-to-original base identification. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261110.SourceOriginalPositiveMeridianPeriod
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDGeometry ASDNormalConventions
open ASDCharacteristicNumbers EndpointIndexContracts
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm
open KnotHolonomy.ContractRevision20261029.ActualNormalResidueAlgebra
open KnotHolonomy.ContractRevision20261031
open NativeNormalMeridianCoordinates ActualNormalMeridianRegularBound ActualNormalMeridianAngular
open ActualBoundaryNormalEndPotential ActualNormalMeridianEndBound ActualNormalEndResidueContinuity
open ActualAbelianBoundaryScalarConnection FixedScalarResidueColumn ActualNormalEndResidueEigenvalue
open ActualNormalMeridianScalarLimit ActualNormalMeridianExactPeriod
open FixedClosedCylinderPeriod ActualAbelianCylinderPeriod
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Exactly the original physical first line in the retained end frame. -/
theorem originalEndReduction_firstColumn
    (hR : ReductionEndCondition S.bundle S.normalReduction) (side : Bool) (s : Circle) :
    let p := originalEndSurfaceAtTwo (d := d) side s
    let q : S.normalReduction.neighborhood :=
      ⟨Completion.surfaceMap d p,S.normalReduction.contains_surface ⟨p,rfl⟩⟩
    originalAmbientEndResidueColumn S.completion S.bundle S.normalReduction side q firstUnit=
      diagonalColumn 1 := by
  letI := S.completion.ambientCharts
  let p := originalEndSurfaceAtTwo (d := d) side s
  let q : S.normalReduction.neighborhood :=
    ⟨Completion.surfaceMap d p,S.normalReduction.contains_surface ⟨p,rfl⟩⟩
  let e := originalAmbientEndFrame S.completion S.bundle side
  have hRP : q.val∈e.baseSet ∧ ∀ v : SU2Model,
      S.normalReduction.projection q (e.symmL ℂ q.val v)=
        e.symmL ℂ q.val ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
    cases side with
    | false => exact hR.2 (s,⟨2,by norm_num⟩)
    | true => exact hR.1 (s,⟨2,by norm_num⟩)
  change originalAmbientEndResidueColumn S.completion S.bundle S.normalReduction
    side q firstUnit=diagonalColumn 1
  rw [←originalEndResidueOperator_readback S.completion S.bundle S.normalReduction
    side q hRP.1 firstUnit]
  change e.continuousLinearMapAt ℂ q.val
    (residueEnd S.bundle S.normalReduction q (e.symmL ℂ q.val firstUnit))=diagonalColumn 1
  rw [residueEnd_apply]
  unfold residueAction
  rw [hRP.2 firstUnit]
  simp only [firstUnit_zero,one_smul,map_smul,map_sub,e.continuousLinearMapAt_symmL hRP.1]
  simp only [diagonalColumn,Complex.ofReal_one,one_mul,firstUnit,two_smul,
    add_sub_cancel_left]

variable (hS : S.GeometryConditions)

include hS in
theorem exists_originalPositiveMeridian_scalar_period_limit
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (hAb : AbelianBoundary S) (side : Bool) (s : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let p := originalEndSurfaceAtTwo (d := d) side s
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∀ epsilon : ℝ, 0 < epsilon → ∃ radius : ℝ, 0 < radius ∧
        ∀ r : ℝ, 0 < r → r < radius →
          ∃ (gamma : ℝ → Complement S.completion) (anchor : physicalEndOpen S.completion side),
            (∀ t : ℝ, (gamma t).val=C.chart (nativeMeridianCoordinates x r t)) ∧
            let beta : ℝ → KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) :=
              fun t => endBoundary S.completion side anchor (gamma t)
            ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ beta ∧
            (∀ t : ℝ, |actualBoundaryCurveScalarIntegrand S side beta t+omega*(1 : ℝ)| < epsilon) ∧
            |actualBoundaryCurveScalarPeriod S side beta+(2*Real.pi)*(omega*(1 : ℝ))| ≤
              (2*Real.pi)*epsilon := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := originalEndSurfaceAtTwo (d := d) side s
  let C := S.metricData.normalCharts p
  let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
  let q : S.normalReduction.neighborhood :=
    ⟨Completion.surfaceMap d p,S.normalReduction.contains_surface ⟨p,rfl⟩⟩
  let v0 := originalAmbientEndResidueColumn S.completion S.bundle S.normalReduction side q firstUnit
  have haxis : omega • v0=diagonalColumn (omega*(1 : ℝ)) := by
    rw [show v0=diagonalColumn 1 from originalEndReduction_firstColumn S hR side s]
    ext i
    simp [diagonalColumn,Complex.real_smul,mul_assoc]
  dsimp only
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
  have hscalar (t : ℝ) : |actualBoundaryCurveScalarIntegrand S side beta t+omega*(1 : ℝ)| < epsilon := by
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
      (actualBoundaryCurveScalarIntegrand S side beta t) omega (1 : ℝ) v v0 haxis
    have hw : |omega| * ‖v-v0‖ ≤ |omega| * delta :=
      mul_le_mul_of_nonneg_left hcl.le (abs_nonneg omega)
    linarith
  refine ⟨gamma,anchor,hval,hbeta,hscalar,?_⟩
  exact actualBoundaryCurveScalarPeriod_bound S side beta hbeta (1 : ℝ) epsilon (fun t => (hscalar t).le)

include hS in
theorem exists_originalPositiveMeridian_exact_scalar_period
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (hAb : AbelianBoundary S) (side : Bool) (s : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let p := originalEndSurfaceAtTwo (d := d) side s
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ R : ℝ, 0<R ∧
      ∃ f : Plane → Boundary (K := K) side,
        ContMDiffOn 𝓘(ℝ,Plane) (𝓡 3) ∞ f (cylinderStrip R) ∧
        (∃ (q0 : Complement S.completion) (anchor : physicalEndOpen S.completion side),
          f=(fun w => endBoundary S.completion side anchor
            (actualNormalComplementChart S.completion C q0 (nativeMeridianCoordinates x w.1 w.2)))) ∧
        (∀ r : ℝ, 0<r → r<R → f (r,2*Real.pi)=f (r,0)) ∧
        (∀ r : ℝ, 0<r → r<R →
          ∀ (gamma : ℝ → Complement S.completion) (anchor : physicalEndOpen S.completion side),
            (∀ t : ℝ, (gamma t).val=C.chart (nativeMeridianCoordinates x r t)) →
            ∀ t : ℝ, f (r,t)=endBoundary S.completion side anchor (gamma t)) ∧
        ∀ r : ℝ, 0<r → r<R →
          actualBoundaryCurveScalarPeriod S side (fun t => f (r,t))= -((2*Real.pi)*(omega)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hlimit := exists_originalPositiveMeridian_scalar_period_limit S hS hR hAb side s
  simp only [mul_one] at hlimit
  obtain ⟨R,hRadius,f,hf,hliteral,hperiodic,hread⟩ := exists_actualNormalEndCylinder S hS side s
  have hconst (a b : ℝ) (ha : 0<a) (haR : a<R) (hb : 0<b) (hbR : b<R) :
      actualBoundaryCurveScalarPeriod S side (fun t => f (a,t))=
        actualBoundaryCurveScalarPeriod S side (fun t => f (b,t)) := by
    have hc := actualBoundaryCylinder_period_eq S side hAb f R (2*Real.pi)
      Real.two_pi_pos.le hf hperiodic a b ha haR hb hbR
    calc
      actualBoundaryCurveScalarPeriod S side (fun t => f (a,t)) =
          ∫ t in (0 : ℝ)..(2*Real.pi), boundaryCylinderScalarForm S side f (a,t) (0,1) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact (boundaryCylinder_angular_readback S side f R hf a ha haR t).symm
      _ = ∫ t in (0 : ℝ)..(2*Real.pi), boundaryCylinderScalarForm S side f (b,t) (0,1) := hc
      _ = actualBoundaryCurveScalarPeriod S side (fun t => f (b,t)) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact boundaryCylinder_angular_readback S side f R hf b hb hbR t
  refine ⟨R,hRadius,f,hf,hliteral,hperiodic,hread,?_⟩
  intro r hr hrR
  by_contra hne
  let I0 := actualBoundaryCurveScalarPeriod S side (fun t => f (r,t))
  let c := (2*Real.pi)*(omega)
  have habs : 0 < |I0+c| := abs_pos.mpr (by
    intro hz
    apply hne
    change I0= -c
    linarith)
  let epsilon := |I0+c| / (2*(2*Real.pi))
  have hepsilon : 0<epsilon := div_pos habs (mul_pos (by norm_num) Real.two_pi_pos)
  obtain ⟨Re,hRe,he⟩ := hlimit epsilon hepsilon
  let a := min R Re/2
  have ha : 0<a := half_pos (lt_min hRadius hRe)
  have haR : a<R := (half_lt_self (lt_min hRadius hRe)).trans_le (min_le_left _ _)
  have haRe : a<Re := (half_lt_self (lt_min hRadius hRe)).trans_le (min_le_right _ _)
  obtain ⟨gamma,anchor,hval,hbeta,hscalar,hbound⟩ := he a ha haRe
  have hcurve : (fun t : ℝ => f (a,t))=
      (fun t => endBoundary S.completion side anchor (gamma t)) :=
    funext (hread a ha haR gamma anchor hval)
  have hc := hconst r a hr hrR ha haR
  rw [hcurve] at hc
  rw [← hc] at hbound
  have hhalf : (2*Real.pi)*epsilon=|I0+c|/2 := by
    have hpi : (2*Real.pi) ≠ 0 := ne_of_gt Real.two_pi_pos
    dsimp [epsilon]
    field_simp [hpi]
    <;> ring
  change |I0+c| ≤ (2*Real.pi)*epsilon at hbound
  rw [hhalf] at hbound
  linarith

end KnotHolonomy.ContractRevision20261110.SourceOriginalPositiveMeridianPeriod
