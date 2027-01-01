import KnotHolonomy.ContractRevision20261031.ActualClosedScalarModelWeak

/-!
The two literal real root readouts of the same original closed scalar
kernel. The coefficient is extracted from the original connection itself.
Its two skew terms are computed from the already checked physical su2
commutator, then substituted into the original weak equation. In
particular no angular model coefficient or holonomy value is inserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualAbelianRootReadouts
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualAbelianScalarCoordinates ActualClosedScalarEuclideanWeak
open ActualClosedScalarLocalL2 ActualClosedScalarModelWeak

def rootReal : HilbertSU2 := WithLp.toLp 2 ((0 : ℝ), (1 : ℂ))
def rootImag : HilbertSU2 := WithLp.toLp 2 ((0 : ℝ), Complex.I)

theorem physical_diagonal_projection (t : ℝ) :
    SU2Coordinates.diagonalProjection (diagonalInjection t) = t := by
  have h : coordinates (coordinateIsometry (t, (0 : ℂ))) = (t, (0 : ℂ)) :=
    coordinateIsometry.symm_apply_apply (t, (0 : ℂ))
  exact congrArg Prod.fst h

theorem adjoint_diagonal_rootReal (t : ℝ) :
    adjoint (diagonalInjection t) rootReal = (2 * t) • rootImag := by
  have h := diagonal_adjoint_coordinates t rootReal
  apply (WithLp.equiv 2 (ℝ × ℂ)).injective
  apply Prod.ext
  · change (adjoint (diagonalInjection t) rootReal).fst = (2 * t) * 0
    rw [h.1, mul_zero]
  · change (adjoint (diagonalInjection t) rootReal).snd = (2 * t) • Complex.I
    rw [h.2]
    change (2 : ℂ) * Complex.I * (t : ℂ) * 1 = (2 * t) • Complex.I
    rw [RCLike.real_smul_eq_coe_mul]
    push_cast
    ring_nf <;> rfl

theorem adjoint_diagonal_rootImag (t : ℝ) :
    adjoint (diagonalInjection t) rootImag = -(2 * t) • rootReal := by
  have h := diagonal_adjoint_coordinates t rootImag
  apply (WithLp.equiv 2 (ℝ × ℂ)).injective
  apply Prod.ext
  · change (adjoint (diagonalInjection t) rootImag).fst = -(2 * t) * 0
    rw [h.1, mul_zero]
  · change (adjoint (diagonalInjection t) rootImag).snd = -(2 * t) • (1 : ℂ)
    rw [h.2]
    change (2 : ℂ) * Complex.I * (t : ℂ) * Complex.I = -(2 * t) • (1 : ℂ)
    rw [RCLike.real_smul_eq_coe_mul]
    push_cast
    calc
      (2 : ℂ) * Complex.I * (t : ℂ) * Complex.I =
          (2 : ℂ) * (t : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring_nf <;> rfl

/-- The coefficient is the diagonal projection of the literal physical
connection evaluated on the original coordinate vector. -/
def scalarModelConnectionCoefficient (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (i : Fin 3) : Model 3 → ℝ := fun x =>
  complementCoordinateExtension K z0 (fun p => SU2Coordinates.diagonalProjection
    (tangentFormToSU2 (𝓡 3) A hA p (complementCoordinateFrame K z0 p (Pi.single i 1))))
    (SphereChart.euclideanCoordinates.symm x)

theorem actual_root_connection_readouts (K : Representative) {nu : ℝ} (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hdiag : ∀ p v, ∃ t : ℝ, A p v = t • KnotHolonomy.Analysis.SU2AngularConnection.H)
    (eta : FixedCone.H K nu) (i : Fin 3) (x : Model 3) :
    scalarCoordinateConnectionReadout K z0 A hA eta i rootReal
        (SphereChart.euclideanCoordinates.symm x) =
      (2 * scalarModelConnectionCoefficient K z0 A hA i x) *
        scalarModelReadout K z0 eta rootImag x ∧
    scalarCoordinateConnectionReadout K z0 A hA eta i rootImag
        (SphereChart.euclideanCoordinates.symm x) =
      -(2 * scalarModelConnectionCoefficient K z0 A hA i x) *
        scalarModelReadout K z0 eta rootReal x := by
  have hp (p : Complement K) :
      inner ℝ (eta p 0) (adjoint (tangentFormToSU2 (𝓡 3) A hA p
        (complementCoordinateFrame K z0 p (Pi.single i 1))) rootReal) =
          (2 * SU2Coordinates.diagonalProjection (tangentFormToSU2 (𝓡 3) A hA p
            (complementCoordinateFrame K z0 p (Pi.single i 1)))) * inner ℝ (eta p 0) rootImag ∧
      inner ℝ (eta p 0) (adjoint (tangentFormToSU2 (𝓡 3) A hA p
        (complementCoordinateFrame K z0 p (Pi.single i 1))) rootImag) =
          -(2 * SU2Coordinates.diagonalProjection (tangentFormToSU2 (𝓡 3) A hA p
            (complementCoordinateFrame K z0 p (Pi.single i 1)))) * inner ℝ (eta p 0) rootReal := by
    obtain ⟨t, ht⟩ := hdiag p (complementCoordinateFrame K z0 p (Pi.single i 1))
    have ha : tangentFormToSU2 (𝓡 3) A hA p
        (complementCoordinateFrame K z0 p (Pi.single i 1)) = diagonalInjection t := by
      apply Subtype.val_injective
      simpa only [tangentFormToSU2_coe, diagonalInjection_coe] using ht
    rw [ha, physical_diagonal_projection, adjoint_diagonal_rootReal,
      adjoint_diagonal_rootImag, real_inner_smul_right, real_inner_smul_right]
    exact ⟨rfl, rfl⟩
  by_cases hx : SphereChart.euclideanCoordinates.symm x ∈ complementCoordinateOpen K z0
  · let p := (complementCoordinateDiffeomorph K z0).symm
      ⟨SphereChart.euclideanCoordinates.symm x, hx⟩
    have he : complementCoordinates K z0 p = SphereChart.euclideanCoordinates.symm x :=
      congrArg Subtype.val ((complementCoordinateDiffeomorph K z0).apply_symm_apply
        ⟨SphereChart.euclideanCoordinates.symm x, hx⟩)
    simpa only [scalarCoordinateConnectionReadout, scalarModelConnectionCoefficient,
      scalarModelReadout, scalarCoordinateReadout, ← he, complementCoordinateExtension_apply] using hp p
  · simp only [scalarCoordinateConnectionReadout, scalarModelConnectionCoefficient,
      scalarModelReadout, scalarCoordinateReadout, complementCoordinateExtension_zero K z0 _ hx,
      mul_zero, neg_zero, and_self]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The same actual closed kernel supplies both local L2 root readouts and
their coupled first-order weak equations with the original coefficient. -/
theorem actual_closedKernel_root_model3_weak
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (eta : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker) :
    let L := ASDGeometry.endKnot (K := K) side
    let u := scalarModelReadout L z0 eta rootReal
    let v := scalarModelReadout L z0 eta rootImag
    let a := scalarModelConnectionCoefficient L z0 (S.boundary side).val (S.boundary side).property.1
    LocallyL2 (scalarModelOpen L z0) u ∧ LocallyL2 (scalarModelOpen L z0) v ∧
      ∀ (i : Fin 3) (phi : Model 3 → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
        tsupport phi ⊆ scalarModelOpen L z0 →
        (Integrable (fun x => fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) * u x +
          phi x * ((2 * a i x) * v x)) ∧
          (∫ x : Model 3, fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) * u x +
            phi x * ((2 * a i x) * v x)) = 0) ∧
        (Integrable (fun x => fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) * v x +
          phi x * (-(2 * a i x) * u x)) ∧
          (∫ x : Model 3, fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) * v x +
            phi x * (-(2 * a i x) * u x)) = 0) := by
  refine ⟨actual_scalar_readout_model3_local _ (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 eta _,
    actual_scalar_readout_model3_local _ (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 eta _, ?_⟩
  intro i phi hp hc hsub
  have hu := actual_closedKernel_scalar_model3_weak S hS hAb side z0 eta heta i phi hp hc hsub rootReal
  have hv := actual_closedKernel_scalar_model3_weak S hS hAb side z0 eta heta i phi hp hc hsub rootImag
  have he := actual_root_connection_readouts (ASDGeometry.endKnot (K := K) side) z0
    (S.boundary side).val (S.boundary side).property.1 (hAb side).2 eta i
  have her := fun x => (he x).1
  have hei := fun x => (he x).2
  refine ⟨?_, ?_⟩
  · simpa only [her] using hu
  · simpa only [hei] using hv

#print axioms adjoint_diagonal_rootReal
#print axioms adjoint_diagonal_rootImag
#print axioms actual_root_connection_readouts
#print axioms actual_closedKernel_root_model3_weak

end KnotHolonomy.ContractRevision20261031.ActualAbelianRootReadouts
