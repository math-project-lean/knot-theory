import KnotHolonomy.Handoff20261011.BirthPeripheralTorusLift
import KnotHolonomy.Handoff20261011.BirthPeripheralRootCocycle
import KnotHolonomy.Handoff20261011.BirthMeridionalCircleExactness
import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialPeripheralMeridian

/-!
# Actual radial-torus primitives from the proved birth peripheral normalization

The smooth primitive belongs to the actual pullback of the same native flat
bundle.  Its correction cover lift is constructed from one common peripheral
coboundary.  Existing smooth local primitives and the existing pullback gluing
theorem then give the literal covariant derivative equation on the whole torus.
The product model is transported only through its proved equality with its
identity model; the actual torus charted space and tangent pullback are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle

namespace KnotHolonomy.Handoff20261011.BirthPeripheralTorusExactness

open KnotHolonomy.Family KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open BirthAdjointFixedSpace BirthPeripheralRootCocycle BirthPeripheralTorusLift
open BirthMeridionalPullbackPrimitive BirthMeridionalDeRham
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
attribute [local instance] pullbackFlatFiber_addCommGroup pullbackFlatFiber_topologicalAddGroup
  pullbackFlatFiber_continuousSMul pullbackSourceTriv_memAtlas pullbackFlatTriv_memAtlas

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)

local instance torusExactComplementLocallyPathConnected :
    LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K

/-- The original literal radial torus map, with its existing product manifold model. -/
def radialTorusMap (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) :
    ContMDiffMap torusModel (𝓡 3) TorusSource (Complement K) ∞ :=
  ⟨radialTubePoint K r hr hrR, radialTubePoint_contMDiff K r hr hrR⟩

/-- Genuine whole-torus covariant exactness in the same native smooth pullback bundle. -/
def NativeTorusExact (α : complementClosedOneForms K b p ρ)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) : Prop :=
  ∃ σ : ContMDiffSection torusModel su2 ∞
      (((radialTorusMap K r hr hrR : TorusSource → Complement K)) *ᵖ
        (complementAdjointBundleCore K b p ρ).Fiber),
    ∀ z, pullbackCoreConnection (𝓡 3) torusModel (complementAdjointBundleCore K b p ρ)
        (radialTorusMap K r hr hrR) σ z =
      pullbackBundleForm (𝓡 3) torusModel (complementAdjointBundleCore K b p ρ)
        (radialTorusMap K r hr hrR) α.val z

/-- Existing local primitives and gluing apply to any actual source whose model is proved self. -/
theorem native_pullback_exact_of_primitive_lift
    (α : complementClosedOneForms K b p ρ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
    (J : ModelWithCorners ℝ V V) [IsManifold J ∞ N] (hJ : J = 𝓘(ℝ, V))
    (f : ContMDiffMap J (𝓡 3) N (Complement K) ∞)
    (lift : C(N, (adjointPrimitiveCore (complementSimplyConnectedOpenCover K) p ρ
      (fun i => complementPrimitiveFunction K b p ρ i α.val)
      (complementClosedOneForm_shift K b p ρ α)).TotalSpace))
    (hprojection : (adjointPrimitiveCore (complementSimplyConnectedOpenCover K) p ρ
      (fun i => complementPrimitiveFunction K b p ρ i α.val)
      (complementClosedOneForm_shift K b p ρ α)).proj ∘ lift = f) :
    ∃ σ : ContMDiffSection J su2 ∞
        ((f : N → Complement K) *ᵖ (complementAdjointBundleCore K b p ρ).Fiber),
      ∀ z, pullbackCoreConnection (𝓡 3) J (complementAdjointBundleCore K b p ρ) f σ z =
        pullbackBundleForm (𝓡 3) J (complementAdjointBundleCore K b p ρ) f α.val z := by
  subst J
  let C := complementSimplyConnectedOpenCover K
  let q := fun i => complementPrimitiveFunction K b p ρ i α.val
  let hshift := complementClosedOneForm_shift K b p ρ α
  let hC := complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ α.val α.val.contMDiff
  let hN := (nativeSmoothOneForm_evaluation_contMDiff α.val).mdifferentiable (by simp)
  let hS := complementNativeClosed_coordinateSymmetry K b p ρ α.val hC hN
    (complementClosedOneForm_native_closed K b p ρ α)
  exact exists_native_pullback_primitive (complementAdjointBundleCore K b p ρ)
    f q (adjointBundleCore_locallyConstant C p ρ) hshift lift hprojection
    (fun i j x hx => adjointTransition_eventually_eq C p ρ i j hx)
    (fun i x hx => complementPrimitiveFunction_contMDiffAt K b p ρ i α.val
      (hC i) (hS i) hx) α.val
    (fun i x hx => complementPrimitiveSection_covariantDerivative K b p ρ i α.val
      ((hC i).differentiableOn (by simp)) (hS i) hx)

/-- One common peripheral coboundary gives an actual whole-torus smooth primitive. -/
theorem nativeTorusExact_of_common_coboundary
    (α : complementClosedOneForms K b p ρ)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
    (η : Path.Homotopic.Quotient b (radialTubePoint K r hr hrR (1, 1))) (Y : su2)
    (hmu : (complementClosedFormCocycle K b p ρ α - coboundaryCocycle ρ Y)
      (radialPeripheralHom K b r hr hrR η peripheralMeridianTorusClass) = 0)
    (hell : (complementClosedFormCocycle K b p ρ α - coboundaryCocycle ρ Y)
      (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass) = 0) :
    NativeTorusExact K b p ρ α r hr hrR := by
  let f := radialTorusMap K r hr hrR
  let fc : C(TorusSource, Complement K) := ⟨f, f.contMDiff.continuous⟩
  let C := complementSimplyConnectedOpenCover K
  let q := fun i => complementPrimitiveFunction K b p ρ i α.val
  let hshift := complementClosedOneForm_shift K b p ρ α
  obtain ⟨lift, hlift⟩ :=
    primitive_peripheral_coboundary_torus_lift C p ρ q hshift fc η Y hmu hell
  have hTorus : IsManifold torusModel ∞ TorusSource := inferInstance
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) TorusSource :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle
  letI : IsManifold torusModel ∞ TorusSource := hTorus
  exact native_pullback_exact_of_primitive_lift K b p ρ α torusModel
    (modelWithCornersSelf_prod (𝕜 := ℝ)).symm f lift hlift

/-- At identified actual birth data, meridian-only cocycle tangency implies genuine torus exactness. -/
theorem birth_nativeTorusExact_of_meridional
    (m : ℕ) (hm : 2 ≤ m) (e : FundamentalGroup (Complement K) b ≃* CPresentation.Presented m)
    (hρ : ρ = (birthAbelianRepresentation m (birthStarAngle m)).comp e.toMonoidHom)
    (α : complementClosedOneForms K b p ρ)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
    (η : Path.Homotopic.Quotient b (radialTubePoint K r hr hrR (1, 1)))
    (hmu : e (basedRadialMeridian K b r hr hrR 1 η) = CPresentation.meridian m)
    (hα : complementClosedFormCocycle K b p ρ α ∈
      meridionalCocycles ρ (basedRadialMeridian K b r hr hrR 1 η)) :
    NativeTorusExact K b p ρ α r hr hrR := by
  obtain ⟨Y, hYmu, _, hYell, _⟩ := exists_identified_birth_peripheral_normalization
    m hm ρ e (basedRadialMeridian K b r hr hrR 1 η)
    (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass) hρ hmu
    (radialLongitude_commutes_basedRadialMeridian K b r hr hrR η).symm
    (complementClosedFormCocycle K b p ρ α) hα
  apply nativeTorusExact_of_common_coboundary K b p ρ α r hr hrR η Y _ hYell
  simpa only [radialPeripheralHom_meridian] using hYmu

/-- Whole-torus exactness of the unchanged original connection through its proven reconstruction. -/
def OriginalNativeTorusExact
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (B : complementOriginalClosedOneForms K A hA)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) : Prop :=
  NativeTorusExact K b p (complementFlatHolonomy K A hA hreg hflat b)
    ((complementClosedReconstruction K A hA hreg hflat b p).symm B) r hr hrR

end KnotHolonomy.Handoff20261011.BirthPeripheralTorusExactness
