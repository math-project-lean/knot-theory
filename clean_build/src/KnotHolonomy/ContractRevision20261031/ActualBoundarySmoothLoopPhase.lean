import KnotHolonomy.ContractRevision20261031.ActualBoundaryMeridianPhaseTransport
import KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit

/-!
Only the smooth closed-loop direction needed for the SAME actual normal
cylinder. Original phase gradients, the genuine manifold derivative and
finite subdivision FTC read its linear transport as minus its retained
physical scalar period. The actual consumer supplies the smooth curve;
there is no rough curve trace, normal form or numerical holonomy input.
SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators unitInterval Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualBoundarySmoothLoopPhase
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualAbelianBoundaryScalarConnection ActualBoundaryKernelBalance
open NativeLocalConeCoordinateReadout ActualBoundaryEndpointHomotopyGrid
open ActualBoundaryPathQuotient ActualBoundaryLoopAffineCocycle
open ActualBoundaryPhaseNativeTransport ActualNormalMeridianScalarLimit
open FixedRootAffineOverlap FixedRootAffineSubdivision FixedRootPhaseFTC
open KnotHolonomy.Topology.CircleFundamentalGroup

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- Literal original scalar integrand of a smooth actual curve. The local
phase gradient is A, so the derivative is obtained by the original chain
rule rather than by a prescribed holonomy formula. -/
theorem actualBoundaryPhase_curve_hasDerivAt (hAb : AbelianBoundary S)
    (gamma : ℝ → Complement (ASDGeometry.endKnot (K:=K) side))
    (hgamma : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ gamma)
    (a : Complement (ASDGeometry.endKnot (K:=K) side)) (t : ℝ)
    (hp : nativeConeModelCoordinates (ASDGeometry.endKnot (K:=K) side) z0 (gamma t)∈
      (actualBoundaryLocalPhaseData S hS z0 side hAb a).domain) :
    HasDerivAt (fun x => (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase
      (nativeConeModelCoordinates (ASDGeometry.endKnot (K:=K) side) z0 (gamma x)))
      (actualBoundaryCurveScalarIntegrand S side gamma t) t := by
  let L := ASDGeometry.endKnot (K:=K) side
  let f : Complement L → ℝ := fun q => (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase
    (nativeConeModelCoordinates L z0 q)
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) f (gamma t) :=
    (actualBoundaryPhase_native_smooth S hS z0 side hAb a (gamma t) hp).mdifferentiableAt (by simp)
  have hc := hgamma.mdifferentiable (by simp) t
  have hcomp : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun x => f (gamma x)) t := hf.comp t hc
  have hd := mvfderiv_comp_apply t hf hc (1 : ℝ)
  change mvfderiv 𝓘(ℝ,ℝ) (fun x => f (gamma x)) t 1=
    mvfderiv (𝓡 3) f (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1) at hd
  rw [mvfderiv_eq_fderiv] at hd
  have ha := actualBoundaryPhase_native_gradient S hS z0 side hAb a (gamma t) hp
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1)
  have hscalar : actualBoundaryCurveScalarIntegrand S side gamma t=
      mvfderiv (𝓡 3) f (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1) := by
    change matrixDiagonalImag ((S.boundary side).val (gamma t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1))=_
    rw [ha]
    simp [matrixDiagonalImag_apply,KnotHolonomy.Analysis.SU2AngularConnection.H,
      Complex.real_smul,f,L]
  exact hcomp.differentiableAt.hasFDerivAt.hasDerivAt.congr_deriv (hd.trans hscalar.symm)

/-- The SAME genuine mapped positive circle and SAME original A. The
actual consumer supplies its smooth angular parametrization internally;
FTC retains MINUS the original scalar period and the doubled root angle. -/
theorem actualBoundaryCircle_phaseRepresentation (hAb : AbelianBoundary S)
    (N : C(Circle,Complement (ASDGeometry.endKnot (K:=K) side)))
    (hgamma : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (fun t : ℝ => N (Circle.exp t))) :
    actualBoundaryLoopPhaseRepresentation S hS z0 side hAb (N 1)
      (FundamentalGroup.map N 1 positiveClass)=
        rootPhaseLinear (-actualBoundaryCurveScalarPeriod S side (fun t : ℝ => N (Circle.exp t))) := by
  let gamma : ℝ → Complement (ASDGeometry.endKnot (K:=K) side) := fun t => N (Circle.exp t)
  let L := ASDGeometry.endKnot (K:=K) side
  let path := positiveLoop.map N.continuous
  let A := actualBoundaryLocalPhaseData S hS z0 side hAb
  let C := nativeConeModelCoordinates L z0
  let d := actualBoundaryPathCoverData S hS z0 side hAb path
  have hell : 0<2*Real.pi := Real.two_pi_pos
  have hint : IntervalIntegrable (actualBoundaryCurveScalarIntegrand S side gamma)
      volume 0 (2*Real.pi) :=
    (actualBoundaryCurveScalarIntegrand_continuous S side gamma hgamma).intervalIntegrable
      0 (2*Real.pi)
  have hderiv (i : ℕ) (hi : i<d.N) (x : ℝ)
      (hx : x∈uIcc ((2*Real.pi)*(d.t i : ℝ)) ((2*Real.pi)*(d.t (i+1) : ℝ))) :
      HasDerivAt (fun y => (A (d.chart i)).phase (C (gamma y)))
        (actualBoundaryCurveScalarIntegrand S side gamma x) x := by
    have hends : (2*Real.pi)*(d.t i : ℝ)≤(2*Real.pi)*(d.t (i+1) : ℝ) :=
      mul_le_mul_of_nonneg_left (d.monotone (Nat.le_succ i)) hell.le
    rw [uIcc_of_le hends] at hx
    have hx0 : 0≤x := (mul_nonneg hell.le (d.t i).property.1).trans hx.1
    have hx1 : x≤2*Real.pi := hx.2.trans
      (mul_le_of_le_one_right hell.le (d.t (i+1)).property.2)
    let v : I := ⟨x/(2*Real.pi),div_nonneg hx0 hell.le,(div_le_one hell).mpr hx1⟩
    have hv : v∈Icc (d.t i) (d.t (i+1)) := by
      constructor
      · change (d.t i : ℝ)≤x/(2*Real.pi)
        apply (le_div_iff₀ hell).mpr
        simpa only [mul_comm] using hx.1
      · change x/(2*Real.pi)≤(d.t (i+1) : ℝ)
        apply (div_le_iff₀ hell).mpr
        simpa only [mul_comm] using hx.2
    have hscale : (2*Real.pi)*(v : ℝ)=x := by dsimp only [v]; field_simp
    have hpatch := d.cover i hi hv
    change C (gamma ((2*Real.pi)*(v : ℝ)))∈(A (d.chart i)).domain at hpatch
    rw [hscale] at hpatch
    exact actualBoundaryPhase_curve_hasDerivAt S hS z0 side hAb gamma hgamma (d.chart i) x hpatch
  exact rootSubdivisionLinear_phase_FTC (fun x : ℝ => C (gamma x)) (2*Real.pi) hell
    d.t d.zero d.monotone d.N d.one d.chart (fun a => (A a).phase)
    (actualBoundaryCurveScalarIntegrand S side gamma) hint hderiv

#print axioms actualBoundaryPhase_curve_hasDerivAt
#print axioms actualBoundaryCircle_phaseRepresentation
end KnotHolonomy.ContractRevision20261031.ActualBoundarySmoothLoopPhase
end
