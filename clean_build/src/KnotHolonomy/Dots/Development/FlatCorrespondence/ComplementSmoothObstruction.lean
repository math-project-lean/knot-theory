import KnotHolonomy.Dots.Development.FlatCorrespondence.SmoothFormCoordinates
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveIntegralLinearity
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveCocycleLinearity
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementNativeObstruction
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential

/-!
# The actual obstruction is linear on native smooth closed one-forms

The form carrier is exactly Mathlib's existing smooth Hom(TM,V) section space.
Closed forms are the kernel of the actual native exterior linear map. All chart
regularity is derived from native smoothness, and geometric linearity is proved
using genuine affine covering lifts and actual Bochner primitive linearity.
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

/-- Only an abbreviation for the existing native smooth Hom-bundle section carrier. -/
abbrev ComplementSmoothOneForms :=
  ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
    (fun x : Complement K => TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b p ρ).Fiber x)

/-- Closed forms are the kernel of the existing actual native exterior differential. -/
def complementClosedOneForms : Submodule ℝ (ComplementSmoothOneForms K b p ρ) :=
  LinearMap.ker (nativeSmoothD1 (complementAdjointConnection K b p ρ))

/-- Membership in the genuine native kernel supplies its literal closedness equation. -/
theorem complementClosedOneForm_native_closed (α : complementClosedOneForms K b p ρ) (x : Complement K) :
    nativeCovariantExteriorDerivative (complementAdjointConnection K b p ρ) α.val
      ((nativeSmoothOneForm_evaluation_contMDiff α.val).mdifferentiable (by simp)) x = 0 :=
  congrFun ((LinearMap.mem_ker).mp α.property) x

/-- Local primitive shifts for an actual native smooth closed form are proved constant. -/
theorem complementClosedOneForm_shift (α : complementClosedOneForms K b p ρ) (i j : Complement K) :
    IsLocallyConstant
      (fun x : ↥((complementAdjointBundleCore K b p ρ).baseSet i ∩
          (complementAdjointBundleCore K b p ρ).baseSet j) =>
        primitiveShift (complementAdjointBundleCore K b p ρ)
          (fun k => complementPrimitiveFunction K b p ρ k α.val) i j x.val) :=
  complementPrimitiveShift_locallyConstant K b p ρ α.val
    (complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ α.val α.val.contMDiff)
    (complementNativeClosed_coordinateSymmetry K b p ρ α.val
      (complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ α.val α.val.contMDiff)
      ((nativeSmoothOneForm_evaluation_contMDiff α.val).mdifferentiable (by simp))
      (complementClosedOneForm_native_closed K b p ρ α)) i j

/-- The actual affine-cover cocycle extracted from a genuine native smooth closed form. -/
def complementClosedFormCocycle (α : complementClosedOneForms K b p ρ) :
    groupCohomology.cocycles₁ (adjointRep ρ) :=
  primitiveMonodromyCocycle (complementSimplyConnectedOpenCover K) p ρ
    (fun i => complementPrimitiveFunction K b p ρ i α.val)
    (complementClosedOneForm_shift K b p ρ α)

/-- Actual geometric monodromy and Bochner-integral linearity bundle the obstruction
into a real-linear map on the native closed-form submodule. -/
def complementClosedFormCocycleLinear :
    complementClosedOneForms K b p ρ →ₗ[ℝ] groupCohomology.cocycles₁ (adjointRep ρ) where
  toFun := complementClosedFormCocycle K b p ρ
  map_add' α β := by
    have h := primitiveMonodromyCocycle_combination (complementSimplyConnectedOpenCover K) p ρ
      (fun i => complementPrimitiveFunction K b p ρ i α.val)
      (fun i => complementPrimitiveFunction K b p ρ i β.val)
      (fun i => complementPrimitiveFunction K b p ρ i (α + β).val)
      (complementClosedOneForm_shift K b p ρ α)
      (complementClosedOneForm_shift K b p ρ β)
      (complementClosedOneForm_shift K b p ρ (α + β)) 1 1 (by
        intro i x hx
        simpa only [one_smul, AddMemClass.coe_add, ContMDiffSection.coe_add] using complementPrimitiveFunction_combination K b p ρ i α.val β.val
          ((complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ α.val α.val.contMDiff i).continuousOn)
          ((complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ β.val β.val.contMDiff i).continuousOn)
          1 1 hx)
    simpa only [one_smul, complementClosedFormCocycle] using h
  map_smul' r α := by
    have h := primitiveMonodromyCocycle_combination (complementSimplyConnectedOpenCover K) p ρ
      (fun i => complementPrimitiveFunction K b p ρ i α.val)
      (fun i => complementPrimitiveFunction K b p ρ i α.val)
      (fun i => complementPrimitiveFunction K b p ρ i (r • α).val)
      (complementClosedOneForm_shift K b p ρ α)
      (complementClosedOneForm_shift K b p ρ α)
      (complementClosedOneForm_shift K b p ρ (r • α)) r 0 (by
        intro i x hx
        simpa only [zero_smul, add_zero, SetLike.val_smul, ContMDiffSection.coe_smul] using complementPrimitiveFunction_combination K b p ρ i α.val α.val
          ((complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ α.val α.val.contMDiff i).continuousOn)
          ((complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ α.val α.val.contMDiff i).continuousOn)
          r 0 hx)
    simpa only [zero_smul, add_zero, complementClosedFormCocycle, RingHom.id_apply] using h

/-- The actual native group-H1 obstruction as a real-linear map. -/
def complementClosedFormH1 :
    complementClosedOneForms K b p ρ →ₗ[ℝ] groupCohomology.H1 (adjointRep ρ) :=
  (groupCohomology.H1π (adjointRep ρ)).hom.comp (complementClosedFormCocycleLinear K b p ρ)

/-- Its kernel is exactly actual smooth native primitives, with regularity
and closedness derived from the native domain carrier itself. -/
theorem complementClosedFormH1_zero_iff_exact (α : complementClosedOneForms K b p ρ) :
    complementClosedFormH1 K b p ρ α = 0 ↔
    ∃ sectionField : (x : Complement K) → (complementAdjointBundleCore K b p ρ).Fiber x,
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, su2)) ∞
        (fun x => (⟨x, sectionField x⟩ : (complementAdjointBundleCore K b p ρ).TotalSpace)) ∧
      ∀ x, complementAdjointConnection K b p ρ sectionField x = α.val x :=
  complementNativePrimitive_H1_zero_iff_exact K b p ρ α.val
    (complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ α.val α.val.contMDiff)
    ((nativeSmoothOneForm_evaluation_contMDiff α.val).mdifferentiable (by simp))
    (complementClosedOneForm_native_closed K b p ρ α)

end KnotHolonomy.Dots.Development.FlatCorrespondence
