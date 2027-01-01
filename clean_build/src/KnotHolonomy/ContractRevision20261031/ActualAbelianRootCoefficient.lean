import KnotHolonomy.ContractRevision20261031.ActualAbelianRootReadouts

/-!
The coefficient in the actual root weak system is smooth on the actual
coordinate image. This is supplied by the original boundary connection's
existing smoothness, evaluation on the original coordinate vector, and
the original coordinate diffeomorphism. No coefficient regularity is added
to the contract inputs.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualAbelianRootCoefficient
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualClosedScalarModelWeak ActualAbelianRootReadouts

/-- Only on the actual open coordinate image is the zero extension used
as a smooth function; no smoothness across its omitted boundary is claimed. -/
theorem scalarCoordinateExtension_contDiffOn (K : Representative) (z0 : Circle)
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (complementCoordinateExtension K z0 f) (complementCoordinateOpen K z0) := by
  have he : (fun x : complementCoordinateOpen K z0 => complementCoordinateExtension K z0 f x) =
      fun x => f ((complementCoordinateDiffeomorph K z0).symm x) := by
    funext x
    exact Subtype.val_injective.extend_apply _ _ x
  have hs : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, ℝ) ∞
      (fun x : complementCoordinateOpen K z0 => complementCoordinateExtension K z0 f x) := by
    rw [he]
    exact hf.comp (complementCoordinateDiffeomorph K z0).symm.contMDiff
  intro x hx
  have ha : ContMDiffAt 𝓘(ℝ, R3) 𝓘(ℝ, ℝ) ∞
      (complementCoordinateExtension K z0 f) x :=
    (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : complementCoordinateOpen K z0))).mp (hs ⟨x, hx⟩)
  exact ha.contDiffAt.contDiffWithinAt

theorem scalarModelConnectionCoefficient_contDiffOn (K : Representative) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (scalarModelConnectionCoefficient K z0 A hA i) (scalarModelOpen K z0) := by
  have hnative : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p => SU2Coordinates.diagonalProjection (tangentFormToSU2 (𝓡 3) A hA p
        (complementCoordinateFrame K z0 p (Pi.single i 1)))) :=
    SU2Coordinates.diagonalProjection.contDiff.comp_contMDiff
      ((tangentFormToSU2_evaluation_contMDiff (𝓡 3) A hA hreg).comp
        (complementCoordinateFrame_contMDiff K z0 (Pi.single i 1)))
  exact (scalarCoordinateExtension_contDiffOn K z0 _ hnative).comp
    SphereChart.euclideanCoordinates.symm.contDiff.contDiffOn (fun _ hx => hx)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actual_boundary_root_coefficient_contDiffOn (side : Bool) (z0 : Circle) (i : Fin 3) :
    ContDiffOn ℝ ∞
      (scalarModelConnectionCoefficient (ASDGeometry.endKnot (K := K) side) z0
        (S.boundary side).val (S.boundary side).property.1 i)
      (scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0) :=
  scalarModelConnectionCoefficient_contDiffOn _ z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2 i

#print axioms scalarCoordinateExtension_contDiffOn
#print axioms scalarModelConnectionCoefficient_contDiffOn
#print axioms actual_boundary_root_coefficient_contDiffOn

end KnotHolonomy.ContractRevision20261031.ActualAbelianRootCoefficient
