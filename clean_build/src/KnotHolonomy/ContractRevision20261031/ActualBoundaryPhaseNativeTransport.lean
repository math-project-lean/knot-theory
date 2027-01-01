import KnotHolonomy.ContractRevision20261031.ActualBoundaryEndpointHomotopyGrid

/-!
The SAME phase already chosen before eta is a local primitive of the
ORIGINAL native boundary connection. Its full SU2 endpoint exponential
therefore solves dU + A U = 0 in every original tangent direction.
The actual inverse coordinate derivative supplies the tangent frame.
No representation, meridian character, omega holonomy, new normal form,
or rough curve value is assumed. SOURCE_ONLY until native validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryPhaseNativeTransport
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace FlatCorrespondence
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualAbelianRootReadouts ActualClosedScalarModelWeak
open NativeLocalConeCoordinateReadout ActualBoundaryEndpointHomotopyGrid

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

theorem nativeModelCoordinates_contMDiff (L : Representative) (anchor : Circle) :
    ContMDiff (𝓡 3) 𝓘(ℝ,Model 3) ∞ (nativeConeModelCoordinates L anchor) :=
  SphereChart.euclideanCoordinates.contDiff.comp_contMDiff
    (complementCoordinates_contMDiff L anchor)

theorem nativeModelCoordinates_frame_derivative
    (L : Representative) (anchor : Circle) (p : Complement L) (i : Fin 3) :
    mvfderiv (𝓡 3) (nativeConeModelCoordinates L anchor) p
        (complementCoordinateFrame L anchor p (Pi.single i 1)) =
      EuclideanSpace.basisFun (Fin 3) ℝ i := by
  have hc := (complementCoordinates_contMDiff L anchor).mdifferentiable (by simp) p
  have hd := clm_mvfderiv_comp (𝓡 3)
    SphereChart.euclideanCoordinates.toContinuousLinearMap hc
  change mvfderiv (𝓡 3) (nativeConeModelCoordinates L anchor) p =
    SphereChart.euclideanCoordinates.toContinuousLinearMap.comp
      (mvfderiv (𝓡 3) (complementCoordinates L anchor) p) at hd
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    complementCoordinateFrame_velocity,euclideanCoordinates_coordinate_direction]

theorem scalarModelConnection_reconstruct
    (L : Representative) (anchor : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement L)) (hA : ∀ p v, A p v ∈ su2)
    (hdiag : ∀ p v, ∃ t : ℝ, A p v = t • H) (p : Complement L) (i : Fin 3) :
    A p (complementCoordinateFrame L anchor p (Pi.single i 1)) =
      scalarModelConnectionCoefficient L anchor A hA i
        (nativeConeModelCoordinates L anchor p) • H := by
  obtain ⟨t,ht⟩ := hdiag p (complementCoordinateFrame L anchor p (Pi.single i 1))
  have ha : tangentFormToSU2 (𝓡 3) A hA p
      (complementCoordinateFrame L anchor p (Pi.single i 1)) = diagonalInjection t := by
    apply Subtype.val_injective
    simpa only [tangentFormToSU2_coe,diagonalInjection_coe] using ht
  simpa only [scalarModelConnectionCoefficient,nativeConeModelCoordinates,
    ContinuousLinearEquiv.symm_apply_apply,complementCoordinateExtension_apply,
    ha,physical_diagonal_projection] using ht

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (anchor : Circle) (side : Bool)

/-- The phase is the existing atlas choice; it is not chosen again. -/
theorem actualBoundaryPhase_native_smooth (hAb : AbelianBoundary S)
    (a p : Complement (ASDGeometry.endKnot (K := K) side))
    (hp : nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor p ∈
      (actualBoundaryLocalPhaseData S hS anchor side hAb a).domain) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞
      (fun q => (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase
        (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor q)) p := by
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb a
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor
  have hphase : ContDiffAt ℝ ∞ A.phase (C p) :=
    A.phase_smooth.contDiffAt (A.domain_isOpen.mem_nhds hp)
  exact ContDiffAt.comp_contMDiffAt (I := 𝓡 3) (g := A.phase) (f := C)
    hphase (nativeModelCoordinates_contMDiff _ anchor).contMDiffAt

/-- All original tangent directions follow from the actual coordinate
frame basis and the retained original scalar coefficient. -/
theorem actualBoundaryPhase_native_gradient (hAb : AbelianBoundary S)
    (a p : Complement (ASDGeometry.endKnot (K := K) side))
    (hp : nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor p ∈
      (actualBoundaryLocalPhaseData S hS anchor side hAb a).domain)
    (v : TangentSpace (𝓡 3) p) :
    (S.boundary side).val p v =
      mvfderiv (𝓡 3)
        (fun q => (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase
          (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor q)) p v • H := by
  let L := ASDGeometry.endKnot (K := K) side
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb a
  let C := nativeConeModelCoordinates L anchor
  let f : Complement L → ℝ := fun q => A.phase (C q)
  have hphase : DifferentiableAt ℝ A.phase (C p) :=
    (A.phase_smooth.contDiffAt (A.domain_isOpen.mem_nhds hp)).differentiableAt (by simp)
  have hC : MDifferentiableAt (𝓡 3) 𝓘(ℝ,Model 3) C p :=
    (nativeModelCoordinates_contMDiff L anchor).mdifferentiable (by simp) p
  have hframe (i : Fin 3) :
      mvfderiv (𝓡 3) f p (complementCoordinateFrame L anchor p (Pi.single i 1)) =
        scalarModelConnectionCoefficient L anchor (S.boundary side).val
          (S.boundary side).property.1 i (C p) := by
    have hd := mvfderiv_comp_apply p hphase.mdifferentiableAt hC
      (complementCoordinateFrame L anchor p (Pi.single i 1))
    change mvfderiv (𝓡 3) f p (complementCoordinateFrame L anchor p (Pi.single i 1)) =
      mvfderiv 𝓘(ℝ,Model 3) A.phase (C p)
        (mvfderiv (𝓡 3) C p (complementCoordinateFrame L anchor p (Pi.single i 1))) at hd
    rw [mvfderiv_eq_fderiv,nativeModelCoordinates_frame_derivative] at hd
    exact hd.trans (A.phase_gradient (C p) hp i)
  let B : R3 →L[ℝ] Matrix2 :=
    ((S.boundary side).val p).comp (complementCoordinateFrame L anchor p)
  let D : R3 →L[ℝ] Matrix2 :=
    ((mvfderiv (𝓡 3) f p).smulRight H).comp (complementCoordinateFrame L anchor p)
  have he : B.toLinearMap = D.toLinearMap := by
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro i
    rw [Pi.basisFun_apply]
    change (S.boundary side).val p (complementCoordinateFrame L anchor p (Pi.single i 1)) =
      mvfderiv (𝓡 3) f p (complementCoordinateFrame L anchor p (Pi.single i 1)) • H
    rw [hframe]
    exact scalarModelConnection_reconstruct L anchor (S.boundary side).val
      (S.boundary side).property.1 (hAb side).2 p i
  have hv := LinearMap.congr_fun he (complementCoordinateDerivativeEquiv L anchor p v)
  simpa only [B,D,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.smulRight_apply,complementCoordinateFrame,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using hv

/-- Full SU2 endpoint exponential in the SAME original local phase. Its
scalar parameter is not a quotient modulo pi. -/
def actualBoundaryPhaseNativeTransport (hAb : AbelianBoundary S)
    (a x y : Complement (ASDGeometry.endKnot (K := K) side)) : SU2 :=
  KnotHolonomy.Family.SU2Characters.meridian
    ((actualBoundaryLocalPhaseData S hS anchor side hAb a).phase
        (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor x) -
      (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase
        (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor y))

@[simp] theorem actualBoundaryPhaseNativeTransport_refl (hAb : AbelianBoundary S)
    (a x : Complement (ASDGeometry.endKnot (K := K) side)) :
    actualBoundaryPhaseNativeTransport S hS anchor side hAb a x x = 1 := by
  simp only [actualBoundaryPhaseNativeTransport,sub_self,meridian_zero]

theorem actualBoundaryPhaseNativeTransport_comp (hAb : AbelianBoundary S)
    (a x y z : Complement (ASDGeometry.endKnot (K := K) side)) :
    actualBoundaryPhaseNativeTransport S hS anchor side hAb a y z *
        actualBoundaryPhaseNativeTransport S hS anchor side hAb a x y =
      actualBoundaryPhaseNativeTransport S hS anchor side hAb a x z := by
  simp only [actualBoundaryPhaseNativeTransport]
  rw [← meridian_add]
  congr 1
  ring

/-- The SAME endpoint exponential satisfies the ORIGINAL native connection
parallel equation, with the minus sign supplied by its endpoint phase.
This is a local equation, not a meridional holonomy-value theorem. -/
theorem actualBoundaryPhaseNativeTransport_parallel (hAb : AbelianBoundary S)
    (a x p : Complement (ASDGeometry.endKnot (K := K) side))
    (hp : nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor p ∈
      (actualBoundaryLocalPhaseData S hS anchor side hAb a).domain)
    (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3)
        (fun q => (actualBoundaryPhaseNativeTransport S hS anchor side hAb a x q : Matrix2)) p v +
      (S.boundary side).val p v *
        (actualBoundaryPhaseNativeTransport S hS anchor side hAb a x p : Matrix2) = 0 := by
  let L := ASDGeometry.endKnot (K := K) side
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb a
  let f : Complement L → ℝ := fun q => A.phase (nativeConeModelCoordinates L anchor q)
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) f p :=
    (actualBoundaryPhase_native_smooth S hS anchor side hAb a p hp).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) (fun _ : Complement L => f x) p :=
    mdifferentiableAt_const
  have harg : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) (fun q => f x-f q) p := hc.sub hf
  have hargD : mvfderiv (𝓡 3) (fun q => f x-f q) p v = -mvfderiv (𝓡 3) f p v := by
    have he := congrArg (fun D => D v) (mvfderiv_fun_sub hc hf)
    simpa only [mvfderiv_const,ContinuousLinearMap.sub_apply,zero_apply,zero_sub,
      ContinuousLinearMap.neg_apply] using he
  have hd := meridianMatrix_mvfderiv (𝓡 3) harg v
  rw [hargD] at hd
  have ha : (S.boundary side).val p v = mvfderiv (𝓡 3) f p v • H :=
    actualBoundaryPhase_native_gradient S hS anchor side hAb a p hp v
  change mvfderiv (𝓡 3) (fun q => (KnotHolonomy.Family.SU2Characters.meridian (f x-f q) : Matrix2)) p v +
    (S.boundary side).val p v * (KnotHolonomy.Family.SU2Characters.meridian (f x-f p) : Matrix2) = 0
  rw [hd,ha]
  simp only [neg_smul,smul_mul_assoc,neg_add_cancel]

#print axioms nativeModelCoordinates_contMDiff
#print axioms nativeModelCoordinates_frame_derivative
#print axioms scalarModelConnection_reconstruct
#print axioms actualBoundaryPhase_native_smooth
#print axioms actualBoundaryPhase_native_gradient
#print axioms actualBoundaryPhaseNativeTransport_refl
#print axioms actualBoundaryPhaseNativeTransport_comp
#print axioms actualBoundaryPhaseNativeTransport_parallel
end KnotHolonomy.ContractRevision20261031.ActualBoundaryPhaseNativeTransport
end
