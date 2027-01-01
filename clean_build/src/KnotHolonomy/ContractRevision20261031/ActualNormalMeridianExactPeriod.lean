import KnotHolonomy.ContractRevision20261031.ActualAbelianCylinderPeriod
import KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit

/-!
The SAME actual normal/end cylinder is constructed internally, with a
fixed chart totalization and fixed genuine end anchor. Original chart and
end geometry make it smooth on 0<r<R and periodic in theta. Its original
scalar boundary period is radius-independent by the verified original
flatness/rectangle direction. The already supplied actual small-circle
estimate therefore fixes every such period to -2*pi*omega*sign, sign=±1.

No positive residue or meridian orientation is chosen. The actual normal
loops have not here been identified with a separately fixed boundary tube
meridian; that genuine class comparison remains a subsequent obligation.
SOURCE_ONLY until matching native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualNormalMeridianExactPeriod
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDGeometry ASDNormalConventions
open EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry NativeNormalComplementChart
open NativeNormalMeridianCoordinates ActualNormalMeridianAngular ActualNormalMeridianRegularBound
open ActualNormalMeridianEndBound ActualAbelianBoundaryScalarConnection
open FixedClosedCylinderPeriod ActualAbelianCylinderPeriod ActualNormalMeridianScalarLimit

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

private theorem endBoundary_anchor_eq
    (G : Geometry d) (side : Bool) (a b : physicalEndOpen G side)
    (q : Complement G) (hq : q.val ∈ actualEndOpen G side) :
    endBoundary G side a q=endBoundary G side b q := by
  unfold endBoundary
  apply congrArg (physicalEndBoundary G side)
  apply Subtype.ext
  rw [physicalEndRetraction_val G side a q hq,physicalEndRetraction_val G side b q hq]

include hS in
/-- A single actual normal/end map for every small radius. Every auxiliary
curve/anchor with the same original normal coordinates has exactly this
boundary readback; no extra end-membership premise is needed there. -/
theorem exists_actualNormalEndCylinder (side : Bool) (s : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let p := originalEndSurfaceAtTwo (d := d) side s
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ R : ℝ, 0<R ∧ ∃ f : Plane → Boundary (K := K) side,
      ContMDiffOn 𝓘(ℝ,Plane) (𝓡 3) ∞ f (cylinderStrip R) ∧
      (∃ (q0 : Complement S.completion) (anchor : physicalEndOpen S.completion side),
        f=(fun w => endBoundary S.completion side anchor
          (actualNormalComplementChart S.completion C q0 (nativeMeridianCoordinates x w.1 w.2)))) ∧
      (∀ r : ℝ, 0<r → r<R → f (r,2*Real.pi)=f (r,0)) ∧
      ∀ r : ℝ, 0<r → r<R →
        ∀ (gamma : ℝ → Complement S.completion) (anchor : physicalEndOpen S.completion side),
          (∀ t : ℝ, (gamma t).val=C.chart (nativeMeridianCoordinates x r t)) →
          ∀ t : ℝ, f (r,t)=endBoundary S.completion side anchor (gamma t) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := originalEndSurfaceAtTwo (d := d) side s
  let C := S.metricData.normalCharts p
  let z := C.chart.symm (Completion.surfaceMap d p)
  let x := baseCoordinates z
  have hp : Completion.surfaceMap d p ∈ C.chart.target := hS.metric.2.1.1 p
  have hz : z ∈ C.chart.source := C.chart.map_target hp
  have hn : z 2=0 ∧ z 3=0 := (C.surface_iff z hz).mp (by
    rw [show C.chart z=Completion.surfaceMap d p from C.chart.right_inv hp]
    exact ⟨p,rfl⟩)
  have haxis : axisCoordinates x=z := by
    ext i
    fin_cases i <;> simp [x,baseCoordinates,axisCoordinates,EuclideanSpace.basisFun_apply,
      hn.1,hn.2]
  have hx : axisCoordinates x ∈ C.chart.source := haxis.symm ▸ hz
  obtain ⟨R0,hR0,hsource⟩ := exists_nativeMeridian_chart_radius S.completion C x hx
  obtain ⟨Rg,hRg,hgeometry⟩ := exists_actualNormalEndMeridian_geometry S hS side s
  let R := min R0 Rg
  have hR : 0<R := lt_min hR0 hRg
  have href : 0<R/2 := half_pos hR
  have hrefG : R/2<Rg := (half_lt_self hR).trans_le (min_le_right _ _)
  have hdata0 := hgeometry (R/2) href hrefG
  let gamma0 := Classical.choose hdata0
  have hg0 := Classical.choose_spec hdata0
  let q0 : Complement S.completion := gamma0 0
  let anchor : physicalEndOpen S.completion side := ⟨q0,(hg0.2.2.2 0).1⟩
  let N : Plane → Model 4 := fun w => nativeMeridianCoordinates x w.1 w.2
  let Gamma : Plane → Complement S.completion := fun w => actualNormalComplementChart S.completion C q0 (N w)
  let f : Plane → Boundary (K := K) side := fun w => endBoundary S.completion side anchor (Gamma w)
  have hN : ContDiff ℝ ∞ N := by
    exact (contDiff_const.add
      ((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).smul contDiff_const)).add
        ((contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)).smul contDiff_const)
  have hsrc (w : Plane) (hw : w ∈ cylinderStrip R) :
      N w ∈ (actualNormalComplementChart S.completion C q0).source := by
    exact (mem_actualNormalComplementChart_source S.completion C q0 (N w)).mpr
      ⟨hsource w.1 hw.1 (hw.2.trans_le (min_le_left _ _)) w.2,
        (nativeMeridianCoordinates_geometry x hw.1 w.2).2.2.1⟩
  have hval (w : Plane) (hw : w ∈ cylinderStrip R) : (Gamma w).val=C.chart (N w) :=
    actualNormalComplementChart_val S.completion C q0 (N w) (hsrc w hw)
  have hend (w : Plane) (hw : w ∈ cylinderStrip R) :
      (Gamma w).val ∈ actualEndOpen S.completion side := by
    have hdata := hgeometry w.1 hw.1 (hw.2.trans_le (min_le_right _ _))
    let gamma := Classical.choose hdata
    have hg := Classical.choose_spec hdata
    have heq : Gamma w=gamma w.2 :=
      Subtype.ext ((hval w hw).trans (hg.2.1 w.2).symm)
    rw [heq]
    exact (hg.2.2.2 w.2).1
  have hf : ContMDiffOn 𝓘(ℝ,Plane) (𝓡 3) ∞ f (cylinderStrip R) := by
    intro w hw
    have hGamma := (actualNormalComplementChart_contMDiffAt S.completion C q0
      (N w) (hsrc w hw)).comp w hN.contMDiff.contMDiffAt
    exact ((endBoundary_contMDiffAt S.completion side anchor (Gamma w) (hend w hw)).comp w
      hGamma).contMDiffWithinAt
  refine ⟨R,hR,f,hf,⟨q0,anchor,rfl⟩,?_,?_⟩
  · intro r hr hrR
    change endBoundary S.completion side anchor
        (actualNormalComplementChart S.completion C q0 (nativeMeridianCoordinates x r (2*Real.pi))) =
      endBoundary S.completion side anchor
        (actualNormalComplementChart S.completion C q0 (nativeMeridianCoordinates x r 0))
    simp [nativeMeridianCoordinates]
  · intro r hr hrR gamma anchor' hg t
    have hrt : (r,t) ∈ cylinderStrip R := ⟨hr,hrR⟩
    have heq : Gamma (r,t)=gamma t := Subtype.ext ((hval (r,t) hrt).trans (hg t).symm)
    change endBoundary S.completion side anchor (Gamma (r,t)) = _
    rw [← heq]
    exact endBoundary_anchor_eq S.completion side anchor anchor' (Gamma (r,t)) (hend (r,t) hrt)

/-- The cylinder angular coefficient is the original curve integrand;
only the genuine manifold chain rule and the literal (0,1) velocity occur. -/
theorem boundaryCylinder_angular_readback (side : Bool)
    (f : Plane → Boundary (K := K) side) (R : ℝ)
    (hf : ContMDiffOn 𝓘(ℝ,Plane) (𝓡 3) ∞ f (cylinderStrip R))
    (r : ℝ) (hr : 0<r) (hrR : r<R) (t : ℝ) :
    boundaryCylinderScalarForm S side f (r,t) (0,1)=
      actualBoundaryCurveScalarIntegrand S side (fun theta => f (r,theta)) t := by
  have hphi : HasFDerivAt (fun theta : ℝ => (r,theta))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
    (hasFDerivAt_const r t).prodMk (hasFDerivAt_id t)
  have hfp := (hf.contMDiffAt
    ((cylinderStrip_isOpen R).mem_nhds (show (r,t) ∈ cylinderStrip R from ⟨hr,hrR⟩))).mdifferentiableAt
      (by simp)
  have hc := coordinatePullback_comp (𝓡 3) (S.boundary side).val f
    (fun theta : ℝ => (r,theta)) t hfp hphi.differentiableAt
  have h := congrArg (fun T : ℝ →L[ℝ] KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 =>
    matrixDiagonalImag (T 1)) hc
  rw [pullbackForm_apply,hphi.fderiv] at h
  exact h.symm

include hS in
/-- Exact periods on the internally constructed original normal/end
cylinder. The eigen-sign comes from the actual physical projection, with
the omega=0 branch internal. No boundary normal form or period is supplied. -/
theorem exists_actualNormalMeridian_exact_scalar_period
    (hAb : AbelianBoundary S) (side : Bool) (s : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let p := originalEndSurfaceAtTwo (d := d) side s
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ sign : ℝ, (sign=1 ∨ sign= -1) ∧ ∃ R : ℝ, 0<R ∧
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
          actualBoundaryCurveScalarPeriod S side (fun t => f (r,t))= -((2*Real.pi)*(omega*sign)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨sign,hsign,hlimit⟩ := exists_actualNormalMeridian_scalar_period_limit S hS hAb side s
  obtain ⟨R,hR,f,hf,hliteral,hperiodic,hread⟩ := exists_actualNormalEndCylinder S hS side s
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
  refine ⟨sign,hsign,R,hR,f,hf,hliteral,hperiodic,hread,?_⟩
  intro r hr hrR
  by_contra hne
  let I0 := actualBoundaryCurveScalarPeriod S side (fun t => f (r,t))
  let c := (2*Real.pi)*(omega*sign)
  have habs : 0 < |I0+c| := abs_pos.mpr (by
    intro hz
    apply hne
    change I0= -c
    linarith)
  let epsilon := |I0+c| / (2*(2*Real.pi))
  have hepsilon : 0<epsilon := div_pos habs (mul_pos (by norm_num) Real.two_pi_pos)
  obtain ⟨Re,hRe,he⟩ := hlimit epsilon hepsilon
  let a := min R Re/2
  have ha : 0<a := half_pos (lt_min hR hRe)
  have haR : a<R := (half_lt_self (lt_min hR hRe)).trans_le (min_le_left _ _)
  have haRe : a<Re := (half_lt_self (lt_min hR hRe)).trans_le (min_le_right _ _)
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

#print axioms exists_actualNormalEndCylinder
#print axioms boundaryCylinder_angular_readback
#print axioms exists_actualNormalMeridian_exact_scalar_period
end KnotHolonomy.ContractRevision20261031.ActualNormalMeridianExactPeriod
end
