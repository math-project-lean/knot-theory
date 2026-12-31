import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementSmoothObstruction
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFlatLinearComplex
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# An injective actual native degree-one de Rham to group-cohomology map

The source is the kernel of the genuine native covariant exterior derivative on
Mathlib smooth Hom-bundle sections, modulo the genuine native derivative range.
The linear map is the actual affine primitive-cover obstruction. Its exact kernel
has already been proved geometrically; native quotient descent gives injectivity.
No surjectivity, peripheral identification, or Hessian/domain equivalence is claimed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)
local instance : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- Only an abbreviation for the existing actual native smooth section space. -/
abbrev ComplementSmoothSections :=
  ContMDiffSection (𝓡 3) su2 ∞ (complementAdjointBundleCore K b p ρ).Fiber

/-- The genuine native covariant differential on actual smooth sections. -/
def complementSmoothD0 : ComplementSmoothSections K b p ρ →ₗ[ℝ] ComplementSmoothOneForms K b p ρ :=
  nativeSmoothD0 (complementAdjointConnection K b p ρ) (complementAdjointConnection_contMDiff K b p ρ)

/-- The actual native derivative range lies in the actual exterior kernel. -/
theorem complementSmoothD0_range_le_closed :
    LinearMap.range (complementSmoothD0 K b p ρ) ≤ complementClosedOneForms K b p ρ :=
  coreChartConnection_smooth_range_le_ker (𝓡 3) (complementAdjointBundleCore K b p ρ)
    (fun i j _ hij => adjointTransition_eventually_eq _ p ρ i j hij)

/-- Exact forms viewed inside the actual closed-form submodule. -/
def complementExactOneForms : Submodule ℝ (complementClosedOneForms K b p ρ) :=
  (LinearMap.range (complementSmoothD0 K b p ρ)).comap (complementClosedOneForms K b p ρ).subtype

/-- The actual native degree-one smooth covariant de Rham quotient. -/
abbrev ComplementNativeDeRhamH1 :=
  (complementClosedOneForms K b p ρ) ⧸ complementExactOneForms K b p ρ

/-- Exact identification of the native geometric obstruction's kernel with the
actual native smooth covariant derivative range. -/
theorem complementClosedFormH1_ker :
    LinearMap.ker (complementClosedFormH1 K b p ρ) = complementExactOneForms K b p ρ := by
  ext α
  rw [LinearMap.mem_ker, complementClosedFormH1_zero_iff_exact]
  change (∃ sectionField : (x : Complement K) → (complementAdjointBundleCore K b p ρ).Fiber x,
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, su2)) ∞
        (fun x => (⟨x, sectionField x⟩ : (complementAdjointBundleCore K b p ρ).TotalSpace)) ∧
      ∀ x, complementAdjointConnection K b p ρ sectionField x = α.val x) ↔
    ∃ sectionField : ComplementSmoothSections K b p ρ,
      complementSmoothD0 K b p ρ sectionField = α.val
  constructor
  · rintro ⟨sectionField, hsection, hexact⟩
    refine ⟨⟨sectionField, hsection⟩, ?_⟩
    apply ContMDiffSection.ext
    exact hexact
  · rintro ⟨sectionField, hexact⟩
    refine ⟨sectionField, sectionField.contMDiff, fun x => ?_⟩
    exact DFunLike.congr_fun hexact x

/-- The actual linear obstruction descends through the actual exact-form quotient. -/
def complementDeRhamToGroupH1 :
    ComplementNativeDeRhamH1 K b p ρ →ₗ[ℝ] groupCohomology.H1 (adjointRep ρ) :=
  (complementExactOneForms K b p ρ).liftQ (complementClosedFormH1 K b p ρ)
    (by rw [complementClosedFormH1_ker])

/-- The descended map evaluates on a representative by its proved primitive-cover obstruction. -/
@[simp] theorem complementDeRhamToGroupH1_mk (α : complementClosedOneForms K b p ρ) :
    complementDeRhamToGroupH1 K b p ρ
      ((complementExactOneForms K b p ρ).mkQ α) = complementClosedFormH1 K b p ρ α := rfl

/-- Genuine injectivity of the constructed native de Rham/group-H1 comparison. -/
theorem complementDeRhamToGroupH1_injective :
    Function.Injective (complementDeRhamToGroupH1 K b p ρ) := by
  apply LinearMap.ker_eq_bot.mp
  exact (complementExactOneForms K b p ρ).ker_liftQ_eq_bot
    (complementClosedFormH1 K b p ρ) _ (by rw [complementClosedFormH1_ker])

end KnotHolonomy.Dots.Development.FlatCorrespondence
