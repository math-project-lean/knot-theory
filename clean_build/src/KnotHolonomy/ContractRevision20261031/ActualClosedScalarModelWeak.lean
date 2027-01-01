import KnotHolonomy.ContractRevision20261031.ActualClosedScalarLocalL2
import KnotHolonomy.ContractRevision20261031.ActualAbelianScalarCoordinates
import KnotHolonomy.ContractRevision20261031.ActualKnotComplementPaths

/-!
The same original scalar weak equation in the existing Model3 coordinates.
The norm change is an explicit volume-preserving continuous linear map.
The actual globally diagonal connection is then evaluated on the literal
diagonal physical generator, giving its zero weak gradient with local L2
proved from the original Hilbert element. The actual coordinate image is
connected by the independently proved paths in the original Complement.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarModelWeak
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualClosedScalarEuclideanWeak ActualClosedScalarLocalL2 ActualAbelianScalarCoordinates

def scalarModelOpen (K : Representative) (z0 : Circle) : Set (Model 3) :=
  SphereChart.euclideanCoordinates.symm ⁻¹' complementCoordinateOpen K z0

def scalarModelReadout (K : Representative) {nu : ℝ} (z0 : Circle)
    (eta : FixedCone.H K nu) (X : HilbertSU2) : Model 3 → ℝ :=
  fun x => scalarCoordinateReadout K z0 eta X (SphereChart.euclideanCoordinates.symm x)

theorem scalarModelOpen_isOpen (K : Representative) (z0 : Circle) :
    IsOpen (scalarModelOpen K z0) :=
  (complementCoordinateOpen K z0).isOpen.preimage SphereChart.euclideanCoordinates.symm.continuous

theorem scalarModelOpen_isPreconnected (K : Representative) (z0 : Circle) :
    IsPreconnected (scalarModelOpen K z0) := by
  letI := ActualKnotComplementPaths.actualComplement_connected K
  let F : Complement K → Model 3 := fun p =>
    SphereChart.euclideanCoordinates (complementCoordinates K z0 p)
  have hF : Continuous F := SphereChart.euclideanCoordinates.continuous.comp
    (complementCoordinates_contMDiff K z0).continuous
  have he : range F = scalarModelOpen K z0 := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      change SphereChart.euclideanCoordinates.symm
        (SphereChart.euclideanCoordinates (complementCoordinates K z0 p)) ∈
          complementCoordinateOpen K z0
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (complementCoordinateDiffeomorph K z0 p).property
    · intro hx
      let p := (complementCoordinateDiffeomorph K z0).symm
        ⟨SphereChart.euclideanCoordinates.symm x, hx⟩
      refine ⟨p, ?_⟩
      have hp : complementCoordinates K z0 p = SphereChart.euclideanCoordinates.symm x :=
        congrArg Subtype.val ((complementCoordinateDiffeomorph K z0).apply_symm_apply
          ⟨SphereChart.euclideanCoordinates.symm x, hx⟩)
      change SphereChart.euclideanCoordinates (complementCoordinates K z0 p) = x
      rw [hp, ContinuousLinearEquiv.apply_symm_apply]
  rw [← he]
  exact isPreconnected_range hF

theorem euclideanCoordinates_coordinate_direction (i : Fin 3) :
    SphereChart.euclideanCoordinates (Pi.single i 1) = EuclideanSpace.basisFun (Fin 3) ℝ i := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actual_closedKernel_scalar_model3_weak
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (eta : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker)
    (i : Fin 3) (phi : Model 3 → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi)
    (hsub : tsupport phi ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0)
    (X : HilbertSU2) :
    let L := ASDGeometry.endKnot (K := K) side
    let f := fun x => fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
      scalarModelReadout L z0 eta X x + phi x *
        scalarCoordinateConnectionReadout L z0 (S.boundary side).val
          (S.boundary side).property.1 eta i X (SphereChart.euclideanCoordinates.symm x)
    Integrable f ∧ (∫ x : Model 3, f x) = 0 := by
  let L := ASDGeometry.endKnot (K := K) side
  let psi : R3 → ℝ := phi ∘ SphereChart.euclideanCoordinates
  have hpsi : ContDiff ℝ ∞ psi := hphi.comp SphereChart.euclideanCoordinates.contDiff
  have hcpsi : HasCompactSupport psi :=
    hc.comp_isClosedEmbedding SphereChart.euclideanCoordinates.toHomeomorph.isClosedEmbedding
  have hsubpsi : tsupport psi ⊆ complementCoordinateOpen L z0 := by
    intro x hx
    have hh := hsub (tsupport_comp_subset_preimage phi SphereChart.euclideanCoordinates.continuous hx)
    simpa only [scalarModelOpen, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hh
  have hw := actual_closedKernel_scalar_coordinate_weak S hS hAb side z0 eta heta i psi hpsi hcpsi hsubpsi X
  let F : R3 → ℝ := fun x => fderiv ℝ psi x (Pi.single i 1) * scalarCoordinateReadout L z0 eta X x +
    psi x * scalarCoordinateConnectionReadout L z0 (S.boundary side).val
      (S.boundary side).property.1 eta i X x
  have hd (x : Model 3) : fderiv ℝ psi (SphereChart.euclideanCoordinates.symm x) (Pi.single i 1) =
      fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    rw [show psi = phi ∘ SphereChart.euclideanCoordinates from rfl,
      fderiv_comp _ (hphi.differentiable (by simp) _) SphereChart.euclideanCoordinates.differentiableAt,
      SphereChart.euclideanCoordinates.fderiv]
    change fderiv ℝ phi (SphereChart.euclideanCoordinates (SphereChart.euclideanCoordinates.symm x))
      (SphereChart.euclideanCoordinates (Pi.single i 1)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, euclideanCoordinates_coordinate_direction]
  have hFi : Integrable F := hw.1
  have hi := sourceEuclideanCoordinates_symm_measurePreserving.integrable_comp_of_integrable hFi
  have he := sourceEuclideanCoordinates_symm_measurePreserving.integral_comp
    SphereChart.euclideanCoordinates.symm.toHomeomorph.measurableEmbedding F
  have hz : (∫ x : Model 3, F (SphereChart.euclideanCoordinates.symm x)) = 0 := he.trans hw.2
  have hfun : F ∘ SphereChart.euclideanCoordinates.symm =
      (fun x => fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
        scalarModelReadout L z0 eta X x + phi x *
          scalarCoordinateConnectionReadout L z0 (S.boundary side).val
            (S.boundary side).property.1 eta i X (SphereChart.euclideanCoordinates.symm x)) := by
    funext x
    change fderiv ℝ psi (SphereChart.euclideanCoordinates.symm x) (Pi.single i 1) *
        scalarCoordinateReadout L z0 eta X (SphereChart.euclideanCoordinates.symm x) +
        psi (SphereChart.euclideanCoordinates.symm x) *
          scalarCoordinateConnectionReadout L z0 (S.boundary side).val
            (S.boundary side).property.1 eta i X (SphereChart.euclideanCoordinates.symm x) =
      fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
        scalarCoordinateReadout L z0 eta X (SphereChart.euclideanCoordinates.symm x) +
        phi x * scalarCoordinateConnectionReadout L z0 (S.boundary side).val
          (S.boundary side).property.1 eta i X (SphereChart.euclideanCoordinates.symm x)
    have hpsiValue : psi (SphereChart.euclideanCoordinates.symm x) = phi x := by
      change phi (SphereChart.euclideanCoordinates (SphereChart.euclideanCoordinates.symm x)) = phi x
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hd x, hpsiValue]
  rw [hfun] at hi
  change (∫ x : Model 3, (F ∘ SphereChart.euclideanCoordinates.symm) x) = 0 at hz
  rw [hfun] at hz
  exact ⟨hi, hz⟩

theorem actualAbelian_coordinateConnection_diagonal_zero
    (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (eta : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (i : Fin 3) :
    scalarCoordinateConnectionReadout (ASDGeometry.endKnot (K := K) side) z0
      (S.boundary side).val (S.boundary side).property.1 eta i
      (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ))) = 0 := by
  let L := ASDGeometry.endKnot (K := K) side
  have ha (p : Complement L) : adjoint (tangentFormToSU2 (𝓡 3) (S.boundary side).val
      (S.boundary side).property.1 p (complementCoordinateFrame L z0 p (Pi.single i 1)))
        (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ))) = 0 := by
    obtain ⟨t, ht⟩ := (hAb side).2 p (complementCoordinateFrame L z0 p (Pi.single i 1))
    change (S.boundary side).val p (complementCoordinateFrame L z0 p (Pi.single i 1)) =
      t • KnotHolonomy.Analysis.SU2AngularConnection.H at ht
    have hA : tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 p
        (complementCoordinateFrame L z0 p (Pi.single i 1)) = diagonalInjection t := by
      apply Subtype.val_injective
      simpa only [tangentFormToSU2_coe, diagonalInjection_coe] using ht
    rw [hA]
    have he := diagonal_adjoint_coordinates t (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ)))
    apply (WithLp.equiv 2 (ℝ × ℂ)).injective
    apply Prod.ext
    · change (adjoint _ _).fst = 0
      exact he.1
    · change (adjoint _ _).snd = 0
      exact he.2.trans (mul_zero _)
  have he : (fun p : Complement L => inner ℝ (eta p 0)
      (adjoint (tangentFormToSU2 (𝓡 3) (S.boundary side).val
        (S.boundary side).property.1 p (complementCoordinateFrame L z0 p (Pi.single i 1)))
          (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ))))) = (fun _ => (0 : ℝ)) := by
    funext p
    rw [ha p, inner_zero_right]
  change complementCoordinateExtension L z0 _ = (fun _ : R3 => (0 : ℝ))
  rw [he]
  change Subtype.val.extend (fun _ : complementCoordinateOpen L z0 => (0 : ℝ))
      (fun _ : R3 => (0 : ℝ)) = (fun _ : R3 => (0 : ℝ))
  exact Function.extend_const Subtype.val (0 : ℝ)

/-- The original closed scalar kernel supplies the complete local-L2 and
zero ordinary weak-gradient package for its literal diagonal readout. -/
theorem actual_closedKernel_diagonal_model3_weak
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (eta : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker) :
    let L := ASDGeometry.endKnot (K := K) side
    let f := scalarModelReadout L z0 eta (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ)))
    LocallyL2 (scalarModelOpen L z0) f ∧
      ∀ (i : Fin 3) (phi : Model 3 → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
        tsupport phi ⊆ scalarModelOpen L z0 →
        Integrable (fun x => fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) * f x) ∧
          (∫ x : Model 3, fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) * f x) = 0 := by
  refine ⟨actual_scalar_readout_model3_local _ (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 eta _, ?_⟩
  intro i phi hp hc hsub
  have h := actual_closedKernel_scalar_model3_weak S hS hAb side z0 eta heta i phi hp hc hsub
    (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ)))
  simpa only [actualAbelian_coordinateConnection_diagonal_zero S hAb,
    Pi.zero_apply, mul_zero, add_zero] using h

#print axioms scalarModelOpen_isPreconnected
#print axioms actual_closedKernel_scalar_model3_weak
#print axioms actual_closedKernel_diagonal_model3_weak

end KnotHolonomy.ContractRevision20261031.ActualClosedScalarModelWeak
