import KnotHolonomy.Dots.Development.SingularAnalysis.RegularDeckMeasure
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularDeckTestAction
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverMemLp

/-! Genuine L2 and pairing invariance of the actual full deck test action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Actual pointwise equivariance holds for the physical lift of any native
coefficient representative, including the genuine H representatives. -/
theorem regularCoverFunction_equivariant (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (f : Complement K → RealForm) :
    NativeTensorDeckEquivariant K n ell (regularCoverFunction K n ell z₀ f) := by
  intro c hc x
  rw [regularCoverFunction,nativeTubeCoveredParam_deck K n c hc x,
    regularCoverFiberMap_deck K hn ell z₀ c hc x]
  rfl

/-- Genuine L2 integrability of a real physical pairing, on the actual regular measure. -/
theorem regularSource_memLp_inner (K : Representative) (R : ℝ)
    (U F : nativeTubeSourceOpen K → RealForm)
    (hU : MemLp U 2 (regularOpenSourceMeasure K R)) (hF : MemLp F 2 (regularOpenSourceMeasure K R)) :
    Integrable (fun x => ⟪U x,F x⟫_ℝ) (regularOpenSourceMeasure K R) := by
  apply (L2.integrable_inner (hU.toLp U) (hF.toLp F)).congr
  filter_upwards [hU.coeFn_toLp,hF.coeFn_toLp] with x hx hy
  rw [hx,hy]

/-- The genuine test action preserves L2 membership through exact measure
preservation and the actual physical fiber isometry. -/
theorem regularDeckTestAction_memLp (K : Representative) (ell : ℕ) (c : Circle)
    {R : ℝ} (hR : R ≤ innerRadius K) (F : nativeTubeSourceOpen K → RealForm)
    (hF : MemLp F 2 (regularOpenSourceMeasure K R)) :
    MemLp (regularDeckTestAction K ell c F) 2 (regularOpenSourceMeasure K R) :=
  (extendedDeckAction ell c⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
    (hF.comp_measurePreserving (nativeDeckRotation_measurePreserving K c hR))

/-- Actual full physical pairing covariance for an equivariant source field. -/
theorem regularDeckTestAction_pairing (K : Representative) (n ell : ℕ) (c : Circle) (hc : c^n=1)
    (U F : nativeTubeSourceOpen K → RealForm) (hU : NativeTensorDeckEquivariant K n ell U)
    (x : nativeTubeSourceOpen K) :
    ⟪U x,regularDeckTestAction K ell c F x⟫_ℝ =
      ⟪U (nativeDeckRotation K c x),F (nativeDeckRotation K c x)⟫_ℝ := by
  rw [hU c hc x,regularDeckTestAction]
  have h := (extendedDeckAction ell c).inner_map_map (U x)
    (extendedDeckAction ell c⁻¹ (F (nativeDeckRotation K c x)))
  rw [← extendedDeckAction_mul,mul_inv_cancel,extendedDeckAction_one] at h
  exact h.symm

/-- Genuine integrability and integral invariance under every actual deck-root
test action, using the true-speed source measure. -/
theorem regularDeckTestAction_integral (K : Representative) (n ell : ℕ) (c : Circle) (hc : c^n=1)
    {R : ℝ} (hR : R ≤ innerRadius K) (U F : nativeTubeSourceOpen K → RealForm)
    (hU : NativeTensorDeckEquivariant K n ell U)
    (hUL2 : MemLp U 2 (regularOpenSourceMeasure K R))
    (hFL2 : MemLp F 2 (regularOpenSourceMeasure K R)) :
    Integrable (fun x => ⟪U x,regularDeckTestAction K ell c F x⟫_ℝ) (regularOpenSourceMeasure K R) ∧
    (∫ x, ⟪U x,regularDeckTestAction K ell c F x⟫_ℝ ∂regularOpenSourceMeasure K R) =
      ∫ x, ⟪U x,F x⟫_ℝ ∂regularOpenSourceMeasure K R := by
  refine ⟨regularSource_memLp_inner K R U _ hUL2 (regularDeckTestAction_memLp K ell c hR F hFL2), ?_⟩
  simp_rw [regularDeckTestAction_pairing K n ell c hc U F hU]
  exact (nativeDeckRotation_measurePreserving K c hR).integral_comp
    (nativeDeckHomeomorph K c).measurableEmbedding (fun x => ⟪U x,F x⟫_ℝ)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
