import KnotHolonomy.ContractRevision20261031.ActualBoundaryContinuousUntwistedCurl
import KnotHolonomy.ContractRevision20261031.FixedContinuousThreeRectangle

/-!
Finite rectangle Stokes for the SAME actual boundary one-form after the
internally constructed Abelian untwist. The C0 representatives are derived
from the original closed-Hessian kernel, not assumed as input. The chart
and phase are chosen before eta. Individual rough L2 curve values are not
used. SOURCE_ONLY until matching native and recursive-axiom receipts.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryUntwistedRectangle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualBoundaryKernelBalance ActualClosedScalarModelWeak
open ActualBoundaryContinuousUntwistedCurl NativeLocalConeCoordinateReadout
open FixedContinuousThreeRectangle

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

theorem exists_actualBoundaryUntwistedRectangle
    (hAb : AbelianBoundary S) (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    ∃ V : Set (Model 3), IsOpen V ∧
      nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p ∈ V ∧
      V ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0 ∧
      ∃ psi : Model 3 → ℝ, ContDiffOn ℝ ∞ psi V ∧
        psi (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p) = 0 ∧
        (∀ x ∈ V, ∀ d : Fin 3,
          fderiv ℝ psi x (EuclideanSpace.basisFun (Fin 3) ℝ d) =
            ActualAbelianRootReadouts.scalarModelConnectionCoefficient
              (ASDGeometry.endKnot (K := K) side) z0
              (S.boundary side).val (S.boundary side).property.1 d x) ∧
        ∀ eta : actualBoundaryOneFormKernel S hS z0 side,
          ∃ b : Fin 3 → Fin 3 → Model 3 → ℝ,
            (∀ c i, ContinuousOn (b c i) V) ∧
            (∀ c i, actualBoundaryUntwistedReadout S hS z0 side psi eta c i
              =ᵐ[volume.restrict V] b c i) ∧
            ∀ (c k : Fin 3) (t : Model 1) (x0 x1 y0 y1 : ℝ),
              (∀ xy ∈ uIcc x0 x1 ×ˢ uIcc y0 y1, threeRectanglePoint k t xy ∈ V) →
              (∫ y in y0..y1,
                b c (coneHodgeSecond k) (threeRectanglePoint k t (x1,y)) -
                b c (coneHodgeSecond k) (threeRectanglePoint k t (x0,y))) =
              (∫ x in x0..x1,
                b c (coneHodgeFirst k) (threeRectanglePoint k t (x,y1)) -
                b c (coneHodgeFirst k) (threeRectanglePoint k t (x,y0))) := by
  obtain ⟨V,hV,hp,hVU,psi,hpsi,hpsi0,hgrad,hactual⟩ :=
    exists_actualBoundaryContinuousUntwistedCurl S hS z0 side hAb p
  refine ⟨V,hV,hp,hVU,psi,hpsi,hpsi0,hgrad,?_⟩
  intro eta
  obtain ⟨b,hb,hba,hw⟩ := hactual eta
  refine ⟨b,hb,hba,?_⟩
  intro c k t x0 x1 y0 y1 hrect
  have hi : threeTangentialIndex k 0 = coneHodgeFirst k := by fin_cases k <;> rfl
  have hj : threeTangentialIndex k 1 = coneHodgeSecond k := by fin_cases k <;> rfl
  have hweak : ∀ phi : Model 3 → ℝ, ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ V →
      (∫ x, FixedWeakAbelianCurlUntwist.ordinaryCurlTest (b c)
        (threeTangentialIndex k 0) (threeTangentialIndex k 1) phi x) = 0 := by
    intro phi hphi hc hs
    rw [hi,hj]
    exact (hw c k phi hphi hc hs).2
  have h := threeWeakCurl_rectangle V hV (b c) (hb c) k hweak t x0 x1 y0 y1 hrect
  simpa only [hi,hj] using h

#print axioms exists_actualBoundaryUntwistedRectangle
end KnotHolonomy.ContractRevision20261031.ActualBoundaryUntwistedRectangle
end
