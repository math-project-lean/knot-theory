import KnotHolonomy.ContractRevision20261031.ActualClosedScalarCoordinateTests

/-!
The actual compact scalar equation is carried through the original global
complement coordinates. Both metric densities are cancelled by previously
proved measure equalities. The scalar coefficient is the literal L2
representative transported through that diffeomorphism and extended by
zero outside its actual open image. No regularity of this rough scalar is
assumed. The displayed weak identity uses every compact smooth coordinate
test whose support is contained in that image.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarEuclideanWeak
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis ChernSimonsFunctional
open SU2Coordinates SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualClosedScalarCoordinateTests

/-- Integrability and the exact Lebesgue integral follow from actual
cone-volume integrability, even for a rough physical coefficient. -/
theorem inverseDensity_coordinate_integral (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z0 : Circle) (f : Complement K → ℝ)
    (hf : Integrable (fun p => (nativeConeCoordinateDensity K nu z0 p)⁻¹ * f p)
      (patchedConeMeasure K nu)) :
    Integrable (complementCoordinateExtension K z0 f) ∧
      (∫ p, (nativeConeCoordinateDensity K nu z0 p)⁻¹ * f p ∂patchedConeMeasure K nu) =
        ∫ x : R3, complementCoordinateExtension K z0 f x := by
  have hi := patchedConeMeasure_integral_of_integrable K hnu z0 _ hf
  have he : (fun p => patchedConeVolumeRatio K nu z0 p •
      ((nativeConeCoordinateDensity K nu z0 p)⁻¹ * f p)) =
        orientedCoefficient z0 f := by
    funext p
    exact patchedConeOrientedCoefficient_weighted K hnu z0 f p
  rw [he] at hi
  have hc := complementMeasure_integral_coordinates_of_integrable K z0 _ hi.1
  have hec : (fun x : R3 => chartDensity x •
      complementCoordinateExtension K z0 (orientedCoefficient z0 f) x) =
      complementCoordinateExtension K z0 f :=
    funext (orientedCoefficient_coordinates z0 f)
  rw [hec] at hc
  exact ⟨hc.1, hi.2.trans hc.2⟩

def coordinateScalarTest (K : Representative) (z0 : Circle) (phi : R3 → ℝ)
    (hphi : ContDiff ℝ ∞ phi) : ConeSmoothSection K ℝ :=
  ⟨fun p => phi (complementCoordinates K z0 p),
    (contMDiff_trivial_section_iff (𝓡 3) ℝ _).mpr
      (hphi.contMDiff.comp (complementCoordinates_contMDiff K z0))⟩

theorem coordinateScalarTest_hasCompactSupport (K : Representative) (z0 : Circle)
    (phi : R3 → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hsub : tsupport phi ⊆ complementCoordinateOpen K z0) :
    HasCompactSupport (fun p => coordinateScalarTest K z0 phi hphi p) := by
  letI : CompactSpace (tsupport phi) := isCompact_iff_compactSpace.mp hc
  let F : tsupport phi → Complement K := fun x =>
    (complementCoordinateDiffeomorph K z0).symm ⟨x.val, hsub x.property⟩
  have hF : Continuous F := (complementCoordinateDiffeomorph K z0).symm.continuous.comp
    (continuous_subtype_val.subtype_mk (fun x => hsub x.property))
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_range hF)
  intro p hp
  have hz : complementCoordinates K z0 p ∈ tsupport phi :=
    subset_tsupport phi hp
  refine ⟨⟨complementCoordinates K z0 p, hz⟩, ?_⟩
  exact (complementCoordinateDiffeomorph K z0).symm_apply_apply p

theorem coordinateScalarTest_derivative (K : Representative) (z0 : Circle)
    (phi : R3 → ℝ) (hphi : ContDiff ℝ ∞ phi) (p : Complement K) (v : R3) :
    mvfderiv (𝓡 3) (coordinateScalarTest K z0 phi hphi) p
      (complementCoordinateFrame K z0 p v) =
      fderiv ℝ phi (complementCoordinates K z0 p) v := by
  change mvfderiv (𝓡 3) (phi ∘ complementCoordinates K z0) p _ = _
  rw [mvfderiv_comp p ((hphi.differentiable (by simp) _).mdifferentiableAt)
    ((complementCoordinates_contMDiff K z0).mdifferentiable (by simp) p), mvfderiv_eq_fderiv]
  change fderiv ℝ phi _ (mvfderiv (𝓡 3) (complementCoordinates K z0) p
    (complementCoordinateFrame K z0 p v)) = _
  rw [complementCoordinateFrame_velocity]

def scalarCoordinateReadout (K : Representative) {nu : ℝ} (z0 : Circle)
    (eta : FixedCone.H K nu) (X : HilbertSU2) : R3 → ℝ :=
  complementCoordinateExtension K z0 (fun p => inner ℝ (eta p 0) X)

def scalarCoordinateConnectionReadout (K : Representative) {nu : ℝ} (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (eta : FixedCone.H K nu) (i : Fin 3) (X : HilbertSU2) : R3 → ℝ :=
  complementCoordinateExtension K z0 (fun p => inner ℝ (eta p 0)
    (adjoint (tangentFormToSU2 (𝓡 3) A hA p
      (complementCoordinateFrame K z0 p (Pi.single i 1))) X))

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Every genuine compact test in the original coordinate image satisfies
the ordinary weak partial equation for the same physical rough scalar.
The connection term remains literal; no model holonomy value is inserted. -/
theorem actual_closedKernel_scalar_coordinate_weak
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (eta : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker)
    (i : Fin 3) (phi : R3 → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi)
    (hsub : tsupport phi ⊆ complementCoordinateOpen (ASDGeometry.endKnot (K := K) side) z0)
    (X : HilbertSU2) :
    let L := ASDGeometry.endKnot (K := K) side
    let f := fun x => fderiv ℝ phi x (Pi.single i 1) * scalarCoordinateReadout L z0 eta X x +
      phi x * scalarCoordinateConnectionReadout L z0 (S.boundary side).val
        (S.boundary side).property.1 eta i X x
    Integrable f ∧ (∫ x : R3, f x) = 0 := by
  let L := ASDGeometry.endKnot (K := K) side
  let psi := coordinateScalarTest L z0 phi hphi
  have hpsi := coordinateScalarTest_hasCompactSupport L z0 phi hphi hc hsub
  have hw := actual_closedKernel_scalar_coordinate_test S hS hAb side z0 eta heta i psi hpsi X
  let F : Complement L → ℝ := fun p =>
    mvfderiv (𝓡 3) psi p (complementCoordinateFrame L z0 p (Pi.single i 1)) * inner ℝ (eta p 0) X +
      psi p * inner ℝ (eta p 0)
        (adjoint (tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 p
          (complementCoordinateFrame L z0 p (Pi.single i 1))) X)
  have hi := inverseDensity_coordinate_integral L (Nat.cast_ne_zero.mpr hS.metric.1.ne')
    z0 F hw.1
  have he : complementCoordinateExtension L z0 F = fun x =>
      fderiv ℝ phi x (Pi.single i 1) * scalarCoordinateReadout L z0 eta X x +
        phi x * scalarCoordinateConnectionReadout L z0 (S.boundary side).val
          (S.boundary side).property.1 eta i X x := by
    funext x
    by_cases hx : x ∈ complementCoordinateOpen L z0
    · let p := (complementCoordinateDiffeomorph L z0).symm ⟨x, hx⟩
      have hp : complementCoordinates L z0 p = x :=
        congrArg Subtype.val ((complementCoordinateDiffeomorph L z0).apply_symm_apply ⟨x, hx⟩)
      rw [← hp]
      simp only [F, scalarCoordinateReadout, scalarCoordinateConnectionReadout,
        complementCoordinateExtension_apply, psi, coordinateScalarTest_derivative]
      rfl
    · simp only [scalarCoordinateReadout, scalarCoordinateConnectionReadout,
        complementCoordinateExtension_zero L z0 _ hx, mul_zero, add_zero]
  have hz : (∫ x : R3, complementCoordinateExtension L z0 F x) = 0 :=
    hi.2.symm.trans hw.2
  rw [he] at hi hz
  exact ⟨hi.1, hz⟩

#print axioms inverseDensity_coordinate_integral
#print axioms coordinateScalarTest_hasCompactSupport
#print axioms actual_closedKernel_scalar_coordinate_weak

end KnotHolonomy.ContractRevision20261031.ActualClosedScalarEuclideanWeak
