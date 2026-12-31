import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleLocalPrimitives

/-! Actual smooth affine sections in the diagonal slice of the existing cocycle
extension bundle. The native transition action proves preservation of this slice;
Mathlib's smooth convex gluing constructs the section with this extra constraint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance diagonalSectionSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable {M : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup M b →* SU2) (c : groupCohomology.cocycles₁ (adjointRep ρ))
  (hρ : ρ = 1) (hc : ∀ g, SU2Coordinates.rootProjection (c g) = 0)

include hρ hc

/-- Every actual extension transition preserves the root coordinate when the
representation is trivial and the supplied cocycle is diagonal. -/
theorem cocycleExtensionTransition_root (i j : ι) (x : M) (z : su2 × ℝ) :
    SU2Coordinates.rootProjection ((cocycleExtensionBundleCore C p ρ c).coordChange i j x z).1 =
      SU2Coordinates.rootProjection z.1 := by
  change SU2Coordinates.rootProjection (adjointLinear (ρ _) z.1 - z.2 • c _) = _
  have hg (g : FundamentalGroup M b) : ρ g = 1 := by rw [hρ]; rfl
  rw [hg, adjointLinear_one]
  change SU2Coordinates.rootProjection (z.1 - z.2 • c _) = _
  rw [map_sub, map_smul, hc, smul_zero, sub_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The actual extension bundle admits a genuine smooth section in the diagonal
homogeneous slice. The assertion is proved by its native local sections and
smooth convex gluing, with no global trivialization assumed. -/
theorem exists_diagonalCocycleSmoothSection :
    ∃ σ : ContMDiffSection I (su2 × ℝ) ∞ (cocycleExtensionBundleCore C p ρ c).Fiber,
      (∀ x, (σ x).2 = 1) ∧ (∀ x, SU2Coordinates.rootProjection (σ x).1 = 0) := by
  have hex : ∃ σ : ContMDiffSection I (su2 × ℝ) ∞ (cocycleExtensionBundleCore C p ρ c).Fiber,
      ∀ x, (σ x) ∈ {z | SU2Coordinates.rootProjection z.1 = 0 ∧ z.2 = 1} := by
    apply exists_contMDiffSection_forall_mem_convex_of_local I
      (F_fiber := su2 × ℝ) (cocycleExtensionBundleCore C p ρ c).Fiber
      (fun _ => {z | SU2Coordinates.rootProjection z.1 = 0 ∧ z.2 = 1})
    · intro x u hu v hv a d ha hd had
      change SU2Coordinates.rootProjection (a • u.1 + d • v.1) = 0 ∧ a * u.2 + d * v.2 = 1
      constructor
      · rw [map_add, map_smul, map_smul, hu.1, hv.1, smul_zero, smul_zero, add_zero]
      · rw [hu.2, hv.2, mul_one, mul_one, had]
    · intro x
      let i := C.indexAt x
      refine ⟨C.baseSet i, (C.isOpen_baseSet i).mem_nhds (C.mem_baseSet_at x),
        localParallelSection (cocycleExtensionBundleCore C p ρ c) i (0, 1), ?_, ?_⟩
      · intro y hy
        exact (localParallelSection_contMDiffAt I (cocycleExtensionBundleCore C p ρ c)
          i (0, 1) hy).contMDiffWithinAt
      · intro y hy
        constructor
        · exact (cocycleExtensionTransition_root C p ρ c hρ hc i
            ((cocycleExtensionBundleCore C p ρ c).indexAt y) y (0, 1)).trans (map_zero _)
        · rfl
  obtain ⟨σ, hσ⟩ := hex
  exact ⟨σ, fun x => (hσ x).2, fun x => (hσ x).1⟩

variable (σ : ContMDiffSection I (su2 × ℝ) ∞ (cocycleExtensionBundleCore C p ρ c).Fiber)
  (hσroot : ∀ x, SU2Coordinates.rootProjection (σ x).1 = 0)

include hσroot

/-- Every actual local coordinate primitive of the diagonal section stays in the
real diagonal line, including its harmless totalization off the patch. -/
theorem diagonalCocycleLocalPrimitive_root (i : ι) (x : M) :
    SU2Coordinates.rootProjection (cocycleLocalPrimitive C p ρ c I σ i x) = 0 := by
  exact (cocycleExtensionTransition_root C p ρ c hρ hc
    ((cocycleExtensionBundleCore C p ρ c).indexAt x) i x (σ x)).trans (hσroot x)

/-- Differentiating the actual primitive preserves its diagonal range. The
native derivative is taken only at a point of its genuine smooth patch. -/
theorem diagonalCocycleLocalPrimitive_derivative (i : ι) {x : M}
    (hx : x ∈ C.baseSet i) :
    SU2Coordinates.rootProjection.comp (mvfderiv I (cocycleLocalPrimitive C p ρ c I σ i) x) = 0 := by
  have hd := (cocycleLocalPrimitive_contMDiffAt C p ρ c I σ i hx).mdifferentiableAt (by simp)
  rw [← clm_mvfderiv_comp I SU2Coordinates.rootProjection hd]
  have he : (fun y => SU2Coordinates.rootProjection (cocycleLocalPrimitive C p ρ c I σ i y)) =
      (fun _ => (0 : ℂ)) := funext (diagonalCocycleLocalPrimitive_root C p ρ c hρ hc I σ hσroot i)
  rw [he, mvfderiv_const]

end KnotHolonomy.Dots.Development.FlatCorrespondence
