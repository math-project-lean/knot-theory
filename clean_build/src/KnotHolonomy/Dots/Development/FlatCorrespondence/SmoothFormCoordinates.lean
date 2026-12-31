import KnotHolonomy.Dots.Development.GaugeGeometry.NativeComplementPoincare
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth native Hom-bundle forms have smooth actual flat-chart coefficients

The proof evaluates the actual Hom-bundle section on genuine smooth coordinate
fields, then uses native local vector-bundle coordinates. Finite-dimensional
continuous-linear-map smoothness recovers the whole coefficient, with no global
frame or global trivialization of the associated bundle.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Bundle Manifold Set NormedSpace FiberBundle Filter
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The existing actual native chart field is C-infinity on its true chart source. -/
theorem nativeChartCoordinateField_contMDiffAt_infty (a : M) (u : E) {x : M}
    (hx : x ∈ (extChartAt I a).source) :
    ContMDiffAt I I.tangent ∞
      (fun y => (nativeChartCoordinateField I a u y : TangentBundle I M)) x := by
  have hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y : E => (⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) (extChartAt I a x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hu.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hx))
    (isInvertible_mfderiv_extChartAt hx) (by simp)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
local instance formCoordinateLocalTriv_memAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- Actual smoothness of the native Hom-bundle section gives ordinary C-infinity
of the existing coefficient map at every point of its valid local chart. -/
theorem coordinateBundleForm_contDiffAt_of_smoothHom (i : ι) (a : M)
    (B : (x : M) → TangentSpace I x →L[ℝ] Z.Fiber x)
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x => (⟨x, B x⟩ : TotalSpace (E →L[ℝ] F) (fun y => TangentSpace I y →L[ℝ] Z.Fiber y))))
    {x : E} (hx : x ∈ (extChartAt I a).target)
    (hi : (extChartAt I a).symm x ∈ Z.baseSet i) :
    ContDiffAt ℝ ∞ (coordinateBundleForm I Z i B (extChartAt I a).symm) x := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro w
  have hfield := nativeChartCoordinateField_contMDiffAt_infty I a w ((extChartAt I a).map_target hx)
  have hs := (hB ((extChartAt I a).symm x)).clm_bundle_apply hfield
  have hc : ContMDiffAt I 𝓘(ℝ, F) ∞
      (sectionCoordinate Z i (fun y => B y (nativeChartCoordinateField I a w y)))
      ((extChartAt I a).symm x) :=
    ((Z.localTriv i).contMDiffAt_section_iff hi).mp hs
  have hφ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I a).symm x :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) a x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := I) a).mem_nhds hx)
  exact (((hc.comp x hφ).contDiffAt).congr_of_eventuallyEq
    (coordinateBundleForm_chartField_eventuallyEq I Z i a B hx w)).contDiffWithinAt

section Complement
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)
local instance : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K

/-- No extra coefficient regularity is required for a genuine smooth native
one-form section: it follows on every actual complement chart ball. -/
theorem complementCoordinateForm_contDiffOn_of_smoothHom
    (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b p ρ).Fiber x)
    (hB : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ComplementCoordinates →L[ℝ] su2)) ∞
      (fun x => (⟨x, B x⟩ : TotalSpace (ComplementCoordinates →L[ℝ] su2)
        (fun y => TangentSpace (𝓡 3) y →L[ℝ] (complementAdjointBundleCore K b p ρ).Fiber y))))
    (i : Complement K) :
    ContDiffOn ℝ ∞ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) (complementFlatChart K i).target := by
  intro x hx
  exact (coordinateBundleForm_contDiffAt_of_smoothHom (𝓡 3)
    (complementAdjointBundleCore K b p ρ) i i B hB
    (complementFlatChart_target_subset_extChart K i hx) ((complementFlatChart K i).map_target hx)).contDiffWithinAt

end Complement
end KnotHolonomy.Dots.Development.FlatCorrespondence
