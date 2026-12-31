import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementDeRhamReconstruction
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeComplementOneFormCoordinates
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarAdmission
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMinimalHessian

/-!
# Actual compact original forms in the physical native core and minimal domain

The original smooth su2-valued tangent form is included into the existing matrix
boundary and converted by the fixed faithful Hilbert color equivalence. Its
compact support gives compact support of the actual physical frame coefficients.
The genuine compact-core graph then lies in its original minimal graph closure.
No divergence equation or harmonic representative is asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open FlatCorrespondence GaugeGeometry ManifoldConnections SphereIntegration
open FixedConeBridge SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The same actual original one-form in the existing physical zero-plus-one carrier. -/
def originalPhysicalExtended (K : Representative) (B : ComplementOriginalSmoothOneForms K) :
    SmoothExtended K :=
  nativeMatrixExtended K (su2FormToMatrix (𝓡 3) B) (su2FormToMatrix_mem (𝓡 3) B)
    (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) B)

/-- The gauge part is zero and the physical color inclusion returns exactly the original form. -/
theorem originalPhysicalExtended_apply (K : Representative) (B : ComplementOriginalSmoothOneForms K)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    (originalPhysicalExtended K B).1 x = 0 ∧
      toActual ((originalPhysicalExtended K B).2 x v) = B x v := by
  refine ⟨rfl, ?_⟩
  apply Subtype.val_injective
  exact nativeMatrixOneForm_toMatrix K (su2FormToMatrix (𝓡 3) B)
    (su2FormToMatrix_mem (𝓡 3) B) x v

/-- Compact original support controls the same physical coefficients without a bound on the frame. -/
theorem originalPhysicalExtended_hasCompactSupport (K : Representative) (nu : ℝ) (z₀ : Circle)
    (B : ComplementOriginalSmoothOneForms K)
    (hB : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B x))) :
    HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (originalPhysicalExtended K B))) := by
  apply hB.mono
  intro x hx
  change fieldCoordinates K nu z₀ (smoothNativeField K (originalPhysicalExtended K B)) x ≠ 0 at hx
  change (show ComplementCoordinates →L[ℝ] su2 from B x) ≠ 0
  intro hzero
  apply hx
  have hz (v : TangentSpace (𝓡 3) x) : toActual.symm (B x v) = 0 := by
    change toActual.symm ((show ComplementCoordinates →L[ℝ] su2 from B x) v) = 0
    rw [hzero, ContinuousLinearMap.zero_apply, map_zero]
  apply PiLp.ext
  intro i
  fin_cases i <;> first | rfl | exact hz _

/-- The actual compact smooth native core element represented by the original form. -/
def originalPhysicalCompactCore (K : Representative) (nu : ℝ) (z₀ : Circle)
    (B : ComplementOriginalSmoothOneForms K)
    (hB : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B x))) :
    compactSmoothCore K nu z₀ :=
  ⟨originalPhysicalExtended K B, originalPhysicalExtended_hasCompactSupport K nu z₀ B hB⟩

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (B : ComplementOriginalSmoothOneForms K)
  (hB : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B x)))

/-- Its original compact Hessian pair belongs to the original minimal graph closure. -/
theorem originalPhysicalCompactCore_mem_minimalGraph :
    (compactCoreToH K z₀ hnu (originalPhysicalCompactCore K nu z₀ B hB),
      compactCoreToH K z₀ hnu
        (compactCoreHessian K z₀ hnu A hA hreg (originalPhysicalCompactCore K nu z₀ B hB))) ∈
      (minimalHessian K hnu z₀ A hA hreg).graph := by
  rw [minimalHessian_graph_submodule]
  apply subset_closure
  exact ⟨originalPhysicalCompactCore K nu z₀ B hB, rfl⟩

/-- The faithful physical H value therefore lies in the same actual minimal operator domain. -/
theorem originalPhysicalCompactCore_mem_minimalDomain :
    compactCoreToH K z₀ hnu (originalPhysicalCompactCore K nu z₀ B hB) ∈
      (minimalHessian K hnu z₀ A hA hreg).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (originalPhysicalCompactCore_mem_minimalGraph K hnu z₀ A hA hreg B hB)

end KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
