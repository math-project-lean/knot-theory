import KnotHolonomy.Dots.Development.FlatCorrespondence.PullbackMeridionalConstraint
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementSmoothObstruction
import KnotHolonomy.Dots.Development.ReferenceConnection.MeridianHolonomy
import KnotHolonomy.Topology.CircleFundamentalGroup

/-!
# The actual native meridian-only boundary condition

The meridian is the actual positively parametrized normal circle of the existing
tube, at an explicit positive radius. Exactness is required only after restriction
to this actual circle and in the existing native smooth pullback bundle. The
based class includes an explicit actual whisker; no MAIN meridian or preferred
longitude identification is inferred.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Topology.CircleFundamentalGroup
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (K : Representative)

/-- The actual smooth normal-circle map at the specified radius and knot-clock value. -/
def radialMeridianCircleMap (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle) :
    ContMDiffMap (𝓡 1) (𝓡 3) Circle (Complement K) ∞ :=
  ⟨fun z => radialTubePoint K r hr hrR (s, z),
    (radialTubePoint_contMDiff K r hr hrR).comp (contMDiff_const.prodMk contMDiff_id)⟩

/-- The positive circle parameter has the literal existing geometric normal-circle formula. -/
theorem radialMeridianCircleMap_positiveLoop (r : ℝ) (hr : 0 < r)
    (hrR : r < tubeRadius K) (s : Circle) (t : unitInterval) :
    (radialMeridianCircleMap K r hr hrR s (positiveLoop t) : S3) =
      tubeMap K (s, r • circleCoordinates (Circle.exp (2 * Real.pi * (t : ℝ)))) := by
  rw [positiveLoop_apply]
  rfl

/-- The actual based positive normal-circle class, with an explicit actual whisker. -/
def basedRadialMeridian (b : Complement K) (r : ℝ) (hr : 0 < r)
    (hrR : r < tubeRadius K) (s : Circle)
    (η : Path.Homotopic.Quotient b (radialMeridianCircleMap K r hr hrR s 1)) :
    FundamentalGroup (Complement K) b :=
  (η.trans (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk positiveLoop)
    ⟨radialMeridianCircleMap K r hr hrR s, (radialMeridianCircleMap K r hr hrR s).contMDiff.continuous⟩)).trans η.symm

variable (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)
local instance : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
attribute [local instance] pullbackFlatFiber_addCommGroup pullbackFlatFiber_topologicalAddGroup
  pullbackFlatFiber_continuousSMul pullbackSourceTriv_memAtlas pullbackFlatTriv_memAtlas

/-- Genuine covariant exactness on the actual meridian circle, without imposing
any longitude or entire-torus exactness condition. -/
def NativeMeridionalExact (α : complementClosedOneForms K b p ρ)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle) : Prop :=
  ∃ σ : ContMDiffSection (𝓡 1) su2 ∞
      (((radialMeridianCircleMap K r hr hrR s : Circle → Complement K)) *ᵖ
        (complementAdjointBundleCore K b p ρ).Fiber),
    ∀ z, pullbackCoreConnection (𝓡 3) (𝓡 1) (complementAdjointBundleCore K b p ρ)
        (radialMeridianCircleMap K r hr hrR s) σ z =
      pullbackBundleForm (𝓡 3) (𝓡 1) (complementAdjointBundleCore K b p ρ)
        (radialMeridianCircleMap K r hr hrR s) α.val z

/-- The intrinsic actual-circle native boundary condition implies precisely the
existing single-meridian cocycle condition, for the actual based geometric loop. -/
theorem nativeMeridionalExact_cocycle_constraint (α : complementClosedOneForms K b p ρ)
    (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K) (s : Circle)
    (η : Path.Homotopic.Quotient b (radialMeridianCircleMap K r hr hrR s 1))
    (h : NativeMeridionalExact K b p ρ α r hr hrR s) :
    complementClosedFormCocycle K b p ρ α ∈
      meridionalCocycles ρ (basedRadialMeridian K b r hr hrR s η) := by
  obtain ⟨σ, hσ⟩ := h
  let hC := complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ α.val α.val.contMDiff
  let hN := (KnotHolonomy.Dots.Development.GaugeGeometry.nativeSmoothOneForm_evaluation_contMDiff α.val).mdifferentiable (by simp)
  let hS := complementNativeClosed_coordinateSymmetry K b p ρ α.val hC hN
    (complementClosedOneForm_native_closed K b p ρ α)
  refine primitiveCocycle_meridional_of_pullbackPrimitive
    (complementSimplyConnectedOpenCover K) p ρ (radialMeridianCircleMap K r hr hrR s)
    (fun i => complementPrimitiveFunction K b p ρ i α.val)
    (complementClosedOneForm_shift K b p ρ α) ?_ α.val ?_ σ σ.mdifferentiable hσ
    (1 : Circle) (Path.Homotopic.Quotient.mk positiveLoop) η
  · intro i x hx
    exact (complementPrimitiveFunction_contMDiffAt K b p ρ i α.val (hC i) (hS i) hx).mdifferentiableAt (by simp)
  · intro i x hx
    exact complementPrimitiveSection_covariantDerivative K b p ρ i α.val
      ((hC i).differentiableOn (by simp)) (hS i) hx

end KnotHolonomy.Dots.Development.FlatCorrespondence
