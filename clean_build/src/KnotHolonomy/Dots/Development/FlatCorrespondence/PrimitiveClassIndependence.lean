import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveObstructionKernel
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveCocycleLinearity
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential

/-!
# The actual primitive-cover H1 class is independent of actual local primitives

Two genuinely smooth local primitive systems of the same native bundle form
differ by a system whose native derivative is zero. Its actual correction cover
has a global section, so the already proved native H1 obstruction vanishes.
The genuine covering-linearity theorem gives equality of the original classes.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance primitiveIndependenceSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [LocallyPathConnectedSpace M] {ι : Type*} {b : M}
  (C : SimplyConnectedOpenCover M ι) (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup M b →* SU2) (q₁ q₂ : ι → M → su2)
  (h₁ : ∀ i j, IsLocallyConstant (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
    primitiveShift (adjointBundleCore C p ρ) q₁ i j x.val))
  (h₂ : ∀ i j, IsLocallyConstant (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
    primitiveShift (adjointBundleCore C p ρ) q₂ i j x.val))

include h₁ h₂ in
/-- Actual differences inherit the genuine locally constant overlap shifts. -/
theorem primitiveDifference_shift_locallyConstant (i j : ι) :
    IsLocallyConstant (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) (fun k y => q₁ k y - q₂ k y) i j x.val) := by
  have he : (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) (fun k y => q₁ k y - q₂ k y) i j x.val) =
      (fun x : ↥(C.baseSet i ∩ C.baseSet j) =>
        primitiveShift (adjointBundleCore C p ρ) q₁ i j x.val -
        primitiveShift (adjointBundleCore C p ρ) q₂ i j x.val) := by
    funext x
    unfold primitiveShift
    rw [map_sub]
    abel <;> simp only [add_assoc]
  rw [he]
  exact ((h₁ i j).prodMk (h₂ i j)).comp (fun z : su2 × su2 => z.1 - z.2)

/-- Equal actual native primitive derivatives imply equality of the genuine
native group-H1 obstruction classes. No comparison of abstract labels is used. -/
theorem primitiveMonodromyH1_eq_of_same_localDerivative
    (hq₁ : ∀ i x, x ∈ C.baseSet i → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, su2) ∞ (q₁ i) x)
    (hq₂ : ∀ i x, x ∈ C.baseSet i → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, su2) ∞ (q₂ i) x)
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] (adjointBundleCore C p ρ).Fiber x)
    (hB₁ : ∀ i x, x ∈ C.baseSet i →
      coreChartConnection 𝓘(ℝ, E) (adjointBundleCore C p ρ)
        (sectionFromCoordinate (adjointBundleCore C p ρ) i (q₁ i)) x = B x)
    (hB₂ : ∀ i x, x ∈ C.baseSet i →
      coreChartConnection 𝓘(ℝ, E) (adjointBundleCore C p ρ)
        (sectionFromCoordinate (adjointBundleCore C p ρ) i (q₂ i)) x = B x) :
    groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q₁ h₁) =
      groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ q₂ h₂) := by
  let Z := adjointBundleCore C p ρ
  let q := fun i x => q₁ i x - q₂ i x
  let hs := primitiveDifference_shift_locallyConstant C p ρ q₁ q₂ h₁ h₂
  have hZ : ∀ i j x, x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x :=
    fun i j _ hx => adjointTransition_eventually_eq C p ρ i j hx
  have hq : ∀ i x, x ∈ C.baseSet i → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, su2) (q i) x := by
    intro i x hx
    exact ((hq₁ i x hx).sub (hq₂ i x hx)).mdifferentiableAt (by simp)
  have hD : ∀ i x, x ∈ C.baseSet i →
      coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = 0 := by
    intro i x hx
    rw [coreChartConnection_fromCoordinate 𝓘(ℝ, E) Z hZ i (q i) hx (hq i x hx)]
    change (Z.coordChange i (Z.indexAt x) x).comp
      (mvfderiv 𝓘(ℝ, E) (fun y => q₁ i y - q₂ i y) x) = 0
    rw [mvfderiv_fun_sub ((hq₁ i x hx).mdifferentiableAt (by simp))
      ((hq₂ i x hx).mdifferentiableAt (by simp)),
      primitive_coordinate_derivative Z hZ i (q₁ i) hx
        ((hq₁ i x hx).mdifferentiableAt (by simp)) (B x) (hB₁ i x hx),
      primitive_coordinate_derivative Z hZ i (q₂ i) hx
        ((hq₂ i x hx).mdifferentiableAt (by simp)) (B x) (hB₂ i x hx),
      sub_self, ContinuousLinearMap.comp_zero]
  let zeroSection : ContMDiffSection 𝓘(ℝ, E) su2 ∞ Z.Fiber := 0
  have hz : ∀ x, coreChartConnection 𝓘(ℝ, E) Z zeroSection x = 0 := by
    intro x
    exact DFunLike.congr_fun
      (map_zero (nativeSmoothD0 (coreChartConnection 𝓘(ℝ, E) Z)
        (coreChartConnection_contMDiff 𝓘(ℝ, E) Z hZ))) x
  have hc := primitiveMonodromy_H1_zero_of_nativePrimitive C p ρ q hs hq (fun _ => 0) hD
    zeroSection zeroSection.mdifferentiable hz
  have hlin := primitiveMonodromyH1_combination C p ρ q₁ q₂ q h₁ h₂ hs 1 (-1)
    (fun i x hx => by simp [q, sub_eq_add_neg])
  rw [hc, one_smul, neg_one_smul] at hlin
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hlin.symm)

end KnotHolonomy.Dots.Development.FlatCorrespondence
