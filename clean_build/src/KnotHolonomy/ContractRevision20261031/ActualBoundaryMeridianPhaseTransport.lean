import KnotHolonomy.ContractRevision20261031.ActualBoundaryPhaseNativeTransport
import KnotHolonomy.ContractRevision20261031.ActualBoundaryLoopAffineCocycle
import KnotHolonomy.ContractRevision20261031.NativeActualMeridianCurve
import KnotHolonomy.ContractRevision20261031.FixedRootPhaseFTC
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
The linear part of the SAME genuine boundary loop cocycle is read from
the ORIGINAL boundary connection on the literal positive meridian. Local
phase gradients and FTC imply rootPhaseRotate(-integral A_scalar), with
actual planar angle -2*integral A_scalar. Every local derivative and its
integrability is supplied internally. No SU2 global lift or omega
holonomy value is assumed. The original normal/end residue comparison
must still compute this retained physical integral. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators unitInterval Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryMeridianPhaseTransport
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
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
open ActualBoundaryPhaseNativeTransport NativeActualMeridianCurve
open FixedRootAffineOverlap FixedRootAffineSubdivision FixedRootPhaseFTC

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- Literal diagonal matrix coefficient of original A on the actual
intrinsic meridian velocity. The phase or omega does not define it. -/
def actualBoundaryScalarMeridianIntegrand
    (s : TubeAngle) (r : TubeRadial (ASDGeometry.endKnot (K := K) side)) (t : ℝ) : ℝ :=
  matrixDiagonalImag ((S.boundary side).val
    (nativeActualMeridianCurve (ASDGeometry.endKnot (K := K) side) s r t)
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) (nativeActualMeridianCurve
      (ASDGeometry.endKnot (K := K) side) s r) t 1))

def actualBoundaryScalarMeridianPeriod
    (s : TubeAngle) (r : TubeRadial (ASDGeometry.endKnot (K := K) side)) : ℝ :=
  ∫ t in (0 : ℝ)..(2*Real.pi), actualBoundaryScalarMeridianIntegrand S side s r t

theorem actualBoundaryPhase_meridian_hasDerivAt (hAb : AbelianBoundary S)
    (a : Complement (ASDGeometry.endKnot (K := K) side))
    (s : TubeAngle) (r : TubeRadial (ASDGeometry.endKnot (K := K) side)) (t : ℝ)
    (hp : nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
      (nativeActualMeridianCurve (ASDGeometry.endKnot (K := K) side) s r t) ∈
      (actualBoundaryLocalPhaseData S hS z0 side hAb a).domain) :
    HasDerivAt (fun x => (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase
      (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
        (nativeActualMeridianCurve (ASDGeometry.endKnot (K := K) side) s r x)))
      (actualBoundaryScalarMeridianIntegrand S side s r t) t := by
  let L := ASDGeometry.endKnot (K := K) side
  let gamma := nativeActualMeridianCurve L s r
  let f : Complement L → ℝ := fun q => (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase
    (nativeConeModelCoordinates L z0 q)
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) f (gamma t) :=
    (actualBoundaryPhase_native_smooth S hS z0 side hAb a (gamma t) hp).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 3) gamma t :=
    (nativeActualMeridianCurve_contMDiff L s r).mdifferentiable (by simp) t
  have hcomp : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun x => f (gamma x)) t := hf.comp t hc
  have hd := mvfderiv_comp_apply t hf hc (1 : ℝ)
  change mvfderiv 𝓘(ℝ,ℝ) (fun x => f (gamma x)) t 1 =
    mvfderiv (𝓡 3) f (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1) at hd
  rw [mvfderiv_eq_fderiv] at hd
  have ha := actualBoundaryPhase_native_gradient S hS z0 side hAb a (gamma t) hp
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1)
  have hscalar : actualBoundaryScalarMeridianIntegrand S side s r t =
      mvfderiv (𝓡 3) f (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1) := by
    change matrixDiagonalImag ((S.boundary side).val (gamma t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1)) = _
    rw [ha]
    simp [matrixDiagonalImag_apply,KnotHolonomy.Analysis.SU2AngularConnection.H,
      Complex.real_smul,f,L]
  exact hcomp.differentiableAt.hasFDerivAt.hasDerivAt.congr_deriv (hd.trans hscalar.symm)

include hS z0 in
/-- Continuity is obtained locally from the SAME original phase atlas.
No global primitive or boundary normal form is asserted. -/
theorem actualBoundaryScalarMeridianIntegrand_continuous (hAb : AbelianBoundary S)
    (s : TubeAngle) (r : TubeRadial (ASDGeometry.endKnot (K := K) side)) :
    Continuous (actualBoundaryScalarMeridianIntegrand S side s r) := by
  let L := ASDGeometry.endKnot (K := K) side
  let gamma := nativeActualMeridianCurve L s r
  let C := nativeConeModelCoordinates L z0
  have hc : Continuous (fun x : ℝ => C (gamma x)) :=
    (nativeConeModelCoordinates_isOpenEmbedding L z0).continuous.comp
      (nativeActualMeridianCurve_contMDiff L s r).continuous
  apply continuous_iff_continuousAt.mpr
  intro t
  let a := gamma t
  let A := actualBoundaryLocalPhaseData S hS z0 side hAb a
  let f : ℝ → ℝ := fun x => A.phase (C (gamma x))
  have hp : C (gamma t) ∈ A.domain := A.center_mem
  have hs : ContDiffAt ℝ ∞ f t :=
    ((actualBoundaryPhase_native_smooth S hS z0 side hAb a (gamma t) hp).comp t
      (nativeActualMeridianCurve_contMDiff L s r).contMDiffAt).contDiffAt
  have hdc : ContinuousAt (deriv f) t :=
    (hs.derivWithin (m := 0) (by simp)).continuousAt
  have hnear : ∀ᶠ x in 𝓝 t, C (gamma x) ∈ A.domain :=
    hc.continuousAt (A.domain_isOpen.mem_nhds hp)
  apply hdc.congr
  filter_upwards [hnear] with x hx
  exact (actualBoundaryPhase_meridian_hasDerivAt S hS z0 side hAb a s r x hx).deriv

/-- The exact linear part at the genuine positive meridian. Its phase
parameter is the NEGATIVE original scalar connection period, so its root
angle is twice that parameter. No guessed omega sign enters the proof. -/
theorem actualBoundaryMeridian_phaseRepresentation
    (hAb : AbelianBoundary S) (s : TubeAngle)
    (r : TubeRadial (ASDGeometry.endKnot (K := K) side)) :
    actualBoundaryLoopPhaseRepresentation S hS z0 side hAb
        (nativeActualMeridianCurve (ASDGeometry.endKnot (K := K) side) s r 0)
        (FundamentalGroup.fromPath ⟦nativeActualMeridianLoop
          (ASDGeometry.endKnot (K := K) side) s r⟧) =
      rootPhaseLinear (-actualBoundaryScalarMeridianPeriod S side s r) := by
  let L := ASDGeometry.endKnot (K := K) side
  let gamma := nativeActualMeridianCurve L s r
  let path := nativeActualMeridianLoop L s r
  let A := actualBoundaryLocalPhaseData S hS z0 side hAb
  let C := nativeConeModelCoordinates L z0
  let d := actualBoundaryPathCoverData S hS z0 side hAb path
  have hell : 0 < 2*Real.pi := Real.two_pi_pos
  have hint : IntervalIntegrable (actualBoundaryScalarMeridianIntegrand S side s r)
      volume 0 (2*Real.pi) :=
    (actualBoundaryScalarMeridianIntegrand_continuous S hS z0 side hAb s r).intervalIntegrable
      0 (2*Real.pi)
  have hderiv (i : ℕ) (hi : i < d.N) (x : ℝ)
      (hx : x ∈ uIcc ((2*Real.pi)*(d.t i : ℝ)) ((2*Real.pi)*(d.t (i+1) : ℝ))) :
      HasDerivAt (fun y => (A (d.chart i)).phase (C (gamma y)))
        (actualBoundaryScalarMeridianIntegrand S side s r x) x := by
    have hends : (2*Real.pi)*(d.t i : ℝ) ≤ (2*Real.pi)*(d.t (i+1) : ℝ) :=
      mul_le_mul_of_nonneg_left (d.monotone (Nat.le_succ i)) hell.le
    rw [uIcc_of_le hends] at hx
    have hx0 : 0 ≤ x := (mul_nonneg hell.le (d.t i).property.1).trans hx.1
    have hx1 : x ≤ 2*Real.pi := hx.2.trans
      (mul_le_of_le_one_right hell.le (d.t (i+1)).property.2)
    let v : I := ⟨x/(2*Real.pi),div_nonneg hx0 hell.le,(div_le_one hell).mpr hx1⟩
    have hv : v ∈ Icc (d.t i) (d.t (i+1)) := by
      constructor
      · change (d.t i : ℝ) ≤ x/(2*Real.pi)
        apply (le_div_iff₀ hell).mpr
        simpa only [mul_comm] using hx.1
      · change x/(2*Real.pi) ≤ (d.t (i+1) : ℝ)
        apply (div_le_iff₀ hell).mpr
        simpa only [mul_comm] using hx.2
    have hscale : (2*Real.pi)*(v : ℝ) = x := by
      dsimp only [v]
      field_simp
    have hpatch := d.cover i hi hv
    change C (gamma ((2*Real.pi)*(v : ℝ))) ∈ (A (d.chart i)).domain at hpatch
    rw [hscale] at hpatch
    exact actualBoundaryPhase_meridian_hasDerivAt S hS z0 side hAb (d.chart i) s r x hpatch
  have he := rootSubdivisionLinear_phase_FTC (fun x : ℝ => C (gamma x)) (2*Real.pi) hell
    d.t d.zero d.monotone d.N d.one d.chart (fun a => (A a).phase)
    (actualBoundaryScalarMeridianIntegrand S side s r) hint hderiv
  exact he

#print axioms actualBoundaryPhase_meridian_hasDerivAt
#print axioms actualBoundaryScalarMeridianIntegrand_continuous
#print axioms actualBoundaryMeridian_phaseRepresentation
end KnotHolonomy.ContractRevision20261031.ActualBoundaryMeridianPhaseTransport
end
