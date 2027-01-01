import CT01LiteralRationalAbsoluteRestriction
import CT01ActualSmoothOrientationSection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 230000
set_option maxRecDepth 1024
open Set CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralRationalOriginalPointMark
open CT01LiteralIntegralRationalAbsolute CT01ActualSmoothOrientationSection
open CT01IntegralPhysicalChartCompatibility CT01ActualPlaneCubeMark
open CT01ActualSmoothChartSign CT01ActualSmoothChartOverlap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

section Generic
variable {X M : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]

/-- The literal archived PD05.primitivePointOrientation formula: inverse of
the recentered actual chart, then the genuine ℤ→ℚ point coefficient map. -/
def originalPrimitivePointOrientation (n : ℕ) (μ : integralLocalHomology n (0:M))
    (e : OpenPartialHomeomorph X M) (p : X) (hp : p ∈ e.source) : SupportH n ({p}:Set X) :=
  let e0 := recenteredLocalChart e p
  let J := integralLocalHomologyOpenPartialHomeomorphIso n e0 p (recenteredLocalChart_mem e p hp) ≪≫
    eqToIso (congrArg (integralLocalHomology n) (recenteredLocalChart_point e p))
  (integerToRationalRelativeH ({p}ᶜ) n).hom (J.inv.hom μ)

theorem originalPrimitivePointOrientation_eq_current (μ : integralLocalHomology 2 (0:M))
    (e : OpenPartialHomeomorph X M) (p : X) (hp : p ∈ e.source) :
    originalPrimitivePointOrientation 2 μ e p hp =
      (integerToRationalRelativeH ({p}ᶜ) 2).hom (pointMarkInChart μ e p hp) := rfl

end Generic

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold (𝓡 2) ∞ X]

/-- Arbitrary genuine original positive correction, not a choice of abstract
generator. This includes the exact PD06 chosen correction. -/
def rationalOriginalPhysicalPointMark (p : X) (R : E ≃L[ℝ] E) : SupportH 2 ({p}:Set X) :=
  originalPrimitivePointOrientation 2 literalPlaneTwo (correctedSurfaceChart p R) p
    (correctedSurfaceChart_source p p R (mem_chart_source _ _))

theorem rationalOriginalPhysicalPointMark_eq (O : SmoothOrientation (n:=2) X) (p : X)
    (R : E ≃L[ℝ] E) (hR : 0 < R.toContinuousLinearMap.det * physicalSurfaceChartCoefficient O p p) :
    rationalOriginalPhysicalPointMark p R =
      (integerToRationalRelativeH ({p}ᶜ) 2).hom (literalSmoothPointMark O p) := by
  let e := correctedSurfaceChart p R
  let he := correctedSurfaceChart_source p p R (mem_chart_source _ _)
  let f := surfacePointChart O p
  let hf := surfacePointChart_source O p
  have h := correctedSurfaceChart_overlap O p p R (mem_chart_source _ _) hR
  have eq : physicalChartToZeroEquiv 2 e p he = physicalChartToZeroEquiv 2 f p hf :=
    physicalChartToZeroEquiv_positive_overlap e f p he hf h.1 h.2 1 (by simp)
  change originalPrimitivePointOrientation 2 literalPlaneTwo e p he =
    (integerToRationalRelativeH ({p}ᶜ) 2).hom (pointMarkInChart literalPlaneTwo f p hf)
  rw [originalPrimitivePointOrientation_eq_current]
  exact congrArg ((integerToRationalRelativeH ({p}ᶜ) 2).hom)
    (congrArg (fun j : integralLocalHomology 2 p ≃ₗ[ℤ] integralLocalHomology 2 (0:E) =>
      j.symm literalPlaneTwo) eq)

/-- Consume literal actual integral positivity, keeping the identical
absolute chain, actual point p, and historical positive chart prescription. -/
theorem rationalActualPositiveAbsolute_restriction (O : SmoothOrientation (n:=2) X)
    (u : integralSingularHomology 2 X) (h : ∀ p : X,
      integralAbsoluteToRelative 2 ({p}:Set X)ᶜ u = literalSmoothPointMark O p)
    (p : X) (R : E ≃L[ℝ] E)
    (hR : 0 < R.toContinuousLinearMap.det * physicalSurfaceChartCoefficient O p p) :
    (absoluteRestriction 2 {p}).hom ((integerToRationalAbsoluteH X 2).hom u) =
      rationalOriginalPhysicalPointMark p R :=
  (integerToRationalAbsoluteH_restrict 2 {p} u).trans
    ((congrArg ((integerToRationalRelativeH ({p}ᶜ) 2).hom) (h p)).trans
      (rationalOriginalPhysicalPointMark_eq O p R hR).symm)

#print axioms originalPrimitivePointOrientation_eq_current
#print axioms rationalOriginalPhysicalPointMark_eq
#print axioms rationalActualPositiveAbsolute_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralRationalOriginalPointMark
