import KnotHolonomy.Handoff20261011.BirthPeripheralCollarLift
import KnotHolonomy.Handoff20261011.BirthPeripheralTorusExactness

/-!
# Native whole-collar primitives for the actual birth baseline

The primitive lies in the same native adjoint pullback bundle along the
original open collar map.  A genuine correction-cover lift is constructed
from the proved common peripheral normalization.  Existing local smooth
primitives and their existing pullback gluing produce the literal covariant
derivative equation.  The source model is transported only through the
already proved equality, retaining its original product and open-subset atlas.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle

namespace KnotHolonomy.Handoff20261011.BirthPeripheralCollarExactness

open KnotHolonomy.Family KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthAdjointFixedSpace BirthPeripheralRootCocycle BirthPeripheralCollarLift
open BirthPeripheralTorusExactness BirthMeridionalPullbackPrimitive BirthMeridionalDeRham
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
attribute [local instance] pullbackFlatFiber_addCommGroup pullbackFlatFiber_topologicalAddGroup
  pullbackFlatFiber_continuousSMul pullbackSourceTriv_memAtlas pullbackFlatTriv_memAtlas

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)

local instance collarExactComplementLocallyPathConnected :
    LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K

/-- The unchanged actual open collar map, with its original native smooth structure. -/
def collarSmoothMap :
    ContMDiffMap sourceModel (𝓡 3) (collarSourceOpen (innerRadius K)) (Complement K) ∞ :=
  ⟨collarTubeMap K, collarTubeMap_contMDiff K⟩

/-- Genuine native exactness on every point and tangent of the same actual open collar. -/
def NativeCollarExact (α : complementClosedOneForms K b p ρ) : Prop :=
  ∃ σ : ContMDiffSection sourceModel su2 ∞
      (((collarSmoothMap K : collarSourceOpen (innerRadius K) → Complement K)) *ᵖ
        (complementAdjointBundleCore K b p ρ).Fiber),
    ∀ z, pullbackCoreConnection (𝓡 3) sourceModel (complementAdjointBundleCore K b p ρ)
        (collarSmoothMap K) σ z =
      pullbackBundleForm (𝓡 3) sourceModel (complementAdjointBundleCore K b p ρ)
        (collarSmoothMap K) α.val z

/-- The actual common peripheral coboundary constructs the whole-collar smooth primitive. -/
theorem nativeCollarExact_of_common_coboundary
    (α : complementClosedOneForms K b p ρ)
    (η : Path.Homotopic.Quotient b (collarComplementCover K 0)) (Y : su2)
    (hmu : (complementClosedFormCocycle K b p ρ α - coboundaryCocycle ρ Y)
      (collarBasedDeckClass K b η collarMeridianDeck (by
        simpa only [zero_add, collarMeridianDeck] using collarComplementCover_meridian_period K 0)) = 0)
    (hell : (complementClosedFormCocycle K b p ρ α - coboundaryCocycle ρ Y)
      (collarBasedDeckClass K b η collarLongitudeDeck (by
        simpa only [zero_add, collarLongitudeDeck] using collarComplementCover_longitude_period K 0)) = 0) :
    NativeCollarExact K b p ρ α := by
  let C := complementSimplyConnectedOpenCover K
  let q := fun i => complementPrimitiveFunction K b p ρ i α.val
  let hshift := complementClosedOneForm_shift K b p ρ α
  obtain ⟨lift, hlift⟩ :=
    primitive_peripheral_coboundary_collar_lift K b C p ρ q hshift η Y hmu hell
  have hCollar : IsManifold sourceModel ∞ (collarSourceOpen (innerRadius K)) := inferInstance
  letI : ChartedSpace (E1 × KnotNormalTwoFrame.E2) (collarSourceOpen (innerRadius K)) :=
    inferInstanceAs (ChartedSpace (ModelProd E1 KnotNormalTwoFrame.E2)
      (collarSourceOpen (innerRadius K)))
  letI : IsManifold sourceModel ∞ (collarSourceOpen (innerRadius K)) := hCollar
  exact native_pullback_exact_of_primitive_lift K b p ρ α sourceModel sourceModel_eq
    (collarSmoothMap K) lift hlift

/-- The identified actual birth meridian alone forces native exactness on the whole open collar. -/
theorem birth_nativeCollarExact_of_meridional
    (m : ℕ) (hm : 2 ≤ m) (e : FundamentalGroup (Complement K) b ≃* CPresentation.Presented m)
    (hρ : ρ = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (α : complementClosedOneForms K b p ρ)
    (η : Path.Homotopic.Quotient b (collarComplementCover K 0))
    (hmu : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (η.cast rfl (collarRadialBase_eq K))) = CPresentation.meridian m)
    (hα : complementClosedFormCocycle K b p ρ α ∈ meridionalCocycles ρ
      (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) 1 (η.cast rfl (collarRadialBase_eq K)))) :
    NativeCollarExact K b p ρ α := by
  obtain ⟨Y, hYmu, _, hYell, _⟩ := exists_identified_birth_peripheral_normalization
    m hm ρ e
    (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (η.cast rfl (collarRadialBase_eq K)))
    (radialPeripheralHom K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) (η.cast rfl (collarRadialBase_eq K)) peripheralLongitudeTorusClass)
    hρ hmu (radialLongitude_commutes_basedRadialMeridian K b (collarBaseRadius K)
      (collarBaseRadius_pos K) (collarBaseRadius_lt_tube K)
      (η.cast rfl (collarRadialBase_eq K))).symm
    (complementClosedFormCocycle K b p ρ α) hα
  apply nativeCollarExact_of_common_coboundary K b p ρ α η Y
  · rw [collarBasedDeckClass_meridian]
    exact hYmu
  · rw [collarBasedDeckClass_longitude]
    exact hYell

/-- Whole-collar native exactness for the unchanged original connection under its proved reconstruction. -/
def OriginalNativeCollarExact
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (B : complementOriginalClosedOneForms K A hA) : Prop :=
  NativeCollarExact K b p (complementFlatHolonomy K A hA hreg hflat b)
    ((complementClosedReconstruction K A hA hreg hflat b p).symm B)

end KnotHolonomy.Handoff20261011.BirthPeripheralCollarExactness
