import KnotHolonomy.ContractRevision20261031.ActualBoundaryOneFormWeakClosed
import KnotHolonomy.ContractRevision20261031.NativeCompactCoordinateCurlTests

/-!
The literal cyclic coordinate weak curl of the SAME original scalar-zero
closed kernel. The compact native test, its original core admission, the
cone density and change of variables are all supplied internally. The
original connection term is retained without any model substitution.
The result has the full compact-test quantifier and differentiates only
the test. SOURCE_ONLY until matching native and recursive-axiom receipts.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryCoordinateWeakCurl
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis ChernSimonsFunctional
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualBoundaryKernelBalance ActualBoundaryOneFormWeakClosed
open ActualClosedScalarEuclideanWeak NativeCompactCoordinateCurlTests

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

def actualBoundaryCoordinateCurlIntegrand
    (eta : actualBoundaryOneFormKernel S hS z0 side) (k : Fin 3)
    (psi : ConeSmoothSection (ASDGeometry.endKnot (K := K) side) ℝ)
    (X : HilbertSU2) (p : Complement (ASDGeometry.endKnot (K := K) side)) : ℝ :=
  let E := fun i => complementCoordinateFrame (ASDGeometry.endKnot (K := K) side)
    z0 p (Pi.single i 1)
  let a := actualBoundaryOneFormValue S hS z0 side eta p
  let C := fun i => adjoint (tangentFormToSU2 (𝓡 3) (S.boundary side).val
    (S.boundary side).property.1 p (E i)) X
  mvfderiv (𝓡 3) psi p (E (coneHodgeSecond k))*inner ℝ (a (E (coneHodgeFirst k))) X -
    mvfderiv (𝓡 3) psi p (E (coneHodgeFirst k))*inner ℝ (a (E (coneHodgeSecond k))) X +
    psi p*(inner ℝ (a (E (coneHodgeFirst k))) (C (coneHodgeSecond k)) -
      inner ℝ (a (E (coneHodgeSecond k))) (C (coneHodgeFirst k)))

/-- Physical coordinate-test identity, before changing measure. The
unknown covector is still the original L2 representative. -/
theorem actualBoundaryOneFormKernel_coordinate_curl
    (eta : actualBoundaryOneFormKernel S hS z0 side) (k : Fin 3)
    (psi : ConeSmoothSection (ASDGeometry.endKnot (K := K) side) ℝ)
    (hpsi : HasCompactSupport (fun p => psi p)) (X : HilbertSU2) :
    let L := ASDGeometry.endKnot (K := K) side
    let F := fun p => (nativeConeCoordinateDensity L (nu : ℝ) z0 p)⁻¹ *
      actualBoundaryCoordinateCurlIntegrand S hS z0 side eta k psi X p
    Integrable F (patchedConeMeasure L (nu : ℝ)) ∧
      (∫ p, F p ∂patchedConeMeasure L (nu : ℝ)) = 0 := by
  let L := ASDGeometry.endKnot (K := K) side
  let hnu : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.metric.1.ne'
  let v := nativeCoordinateCurlCore L (nu : ℝ) z0 k psi hpsi X
  have hw := actualBoundaryOneFormKernel_weak_closed S hS z0 side eta v
  dsimp only at hw ⊢
  let cov := hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
    (S.boundary side).property.1
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
  have he (p : Complement L) :
      coloredCometric L (nu : ℝ) z0 p (actualBoundaryOneFormValue S hS z0 side eta p)
        (nativeSmoothHodgeD1 L hnu z0 cov hcov v.val.2 p) =
      (nativeConeCoordinateDensity L (nu : ℝ) z0 p)⁻¹ *
        actualBoundaryCoordinateCurlIntegrand S hS z0 side eta k psi X p := by
    change coloredCometric L (nu : ℝ) z0 p (actualBoundaryOneFormValue S hS z0 side eta p)
      (nativeSmoothHodgeD1 L hnu z0 cov hcov (nativeCoordinateCurlOneForm L z0 k psi X) p) = _
    rw [nativeCoordinateCurl_pairing L z0 (S.boundary side).val (S.boundary side).property.1
      (S.boundary side).property.2 hnu k psi X p]
    congr 1
    simp only [actualBoundaryCoordinateCurlIntegrand,inner_add_right,real_inner_smul_right]
    ring
  refine ⟨hw.1.congr (Filter.Eventually.of_forall he),?_⟩
  exact (integral_congr_ae (Filter.Eventually.of_forall he)).symm.trans hw.2

def actualBoundaryCoordinateOneFormReadout
    (eta : actualBoundaryOneFormKernel S hS z0 side) (i : Fin 3) (X : HilbertSU2) : R3 → ℝ :=
  complementCoordinateExtension (ASDGeometry.endKnot (K := K) side) z0 (fun p =>
    inner ℝ (actualBoundaryOneFormValue S hS z0 side eta p
      (complementCoordinateFrame (ASDGeometry.endKnot (K := K) side) z0 p (Pi.single i 1))) X)

def actualBoundaryCoordinateOneFormConnectionReadout
    (eta : actualBoundaryOneFormKernel S hS z0 side) (i j : Fin 3) (X : HilbertSU2) : R3 → ℝ :=
  complementCoordinateExtension (ASDGeometry.endKnot (K := K) side) z0 (fun p =>
    inner ℝ (actualBoundaryOneFormValue S hS z0 side eta p
      (complementCoordinateFrame (ASDGeometry.endKnot (K := K) side) z0 p (Pi.single i 1)))
      (adjoint (tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 p
        (complementCoordinateFrame (ASDGeometry.endKnot (K := K) side) z0 p (Pi.single j 1))) X))

/-- The measure is now exactly ordinary Lebesgue measure on the actual
open coordinate image. The original connection values and rough covector
are zero-extended only outside that image; no regularity there is used. -/
theorem actualBoundaryOneFormKernel_coordinate_weak_curl
    (eta : actualBoundaryOneFormKernel S hS z0 side) (k : Fin 3)
    (phi : R3 → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hsub : tsupport phi ⊆ complementCoordinateOpen (ASDGeometry.endKnot (K := K) side) z0)
    (X : HilbertSU2) :
    let i := coneHodgeFirst k
    let j := coneHodgeSecond k
    let F := fun x =>
      fderiv ℝ phi x (Pi.single j 1)*actualBoundaryCoordinateOneFormReadout S hS z0 side eta i X x -
      fderiv ℝ phi x (Pi.single i 1)*actualBoundaryCoordinateOneFormReadout S hS z0 side eta j X x +
      phi x*(actualBoundaryCoordinateOneFormConnectionReadout S hS z0 side eta i j X x -
        actualBoundaryCoordinateOneFormConnectionReadout S hS z0 side eta j i X x)
    Integrable F ∧ (∫ x : R3, F x) = 0 := by
  let L := ASDGeometry.endKnot (K := K) side
  let psi := coordinateScalarTest L z0 phi hphi
  have hpsi := coordinateScalarTest_hasCompactSupport L z0 phi hphi hc hsub
  have hw := actualBoundaryOneFormKernel_coordinate_curl S hS z0 side eta k psi hpsi X
  dsimp only at hw ⊢
  let F := actualBoundaryCoordinateCurlIntegrand S hS z0 side eta k psi X
  have hm := inverseDensity_coordinate_integral L (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 F hw.1
  have he : complementCoordinateExtension L z0 F = fun x =>
      fderiv ℝ phi x (Pi.single (coneHodgeSecond k) 1)*
        actualBoundaryCoordinateOneFormReadout S hS z0 side eta (coneHodgeFirst k) X x -
      fderiv ℝ phi x (Pi.single (coneHodgeFirst k) 1)*
        actualBoundaryCoordinateOneFormReadout S hS z0 side eta (coneHodgeSecond k) X x +
      phi x*(actualBoundaryCoordinateOneFormConnectionReadout S hS z0 side eta
          (coneHodgeFirst k) (coneHodgeSecond k) X x -
        actualBoundaryCoordinateOneFormConnectionReadout S hS z0 side eta
          (coneHodgeSecond k) (coneHodgeFirst k) X x) := by
    funext x
    by_cases hx : x ∈ complementCoordinateOpen L z0
    · let p := (complementCoordinateDiffeomorph L z0).symm ⟨x,hx⟩
      have hp : complementCoordinates L z0 p = x :=
        congrArg Subtype.val ((complementCoordinateDiffeomorph L z0).apply_symm_apply ⟨x,hx⟩)
      rw [← hp]
      simp only [F,actualBoundaryCoordinateCurlIntegrand,
        actualBoundaryCoordinateOneFormReadout,actualBoundaryCoordinateOneFormConnectionReadout,psi]
      dsimp only [L] at hp ⊢
      simp only [complementCoordinateExtension_apply,actualBoundaryCoordinateCurlIntegrand,
        coordinateScalarTest_derivative]
      rfl
    · dsimp only [L] at hx ⊢
      simp only [actualBoundaryCoordinateOneFormReadout,
        actualBoundaryCoordinateOneFormConnectionReadout,
        complementCoordinateExtension_zero (ASDGeometry.endKnot (K := K) side) z0 _ hx,
        mul_zero,sub_zero,zero_sub,add_zero]
  rw [he] at hm
  exact ⟨hm.1,hm.2.symm.trans hw.2⟩

#print axioms actualBoundaryOneFormKernel_coordinate_curl
#print axioms actualBoundaryOneFormKernel_coordinate_weak_curl
end KnotHolonomy.ContractRevision20261031.ActualBoundaryCoordinateWeakCurl
end
