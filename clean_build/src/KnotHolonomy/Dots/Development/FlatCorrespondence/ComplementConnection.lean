import KnotHolonomy.Dots.Development.FlatCorrespondence.FundamentalBundle
import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleFlatness
import KnotHolonomy.Dots.Development.FlatCorrespondence.ManifoldCover
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrincipalAction

/-!
# Constructed bundle connections on the actual knot complement

All geometry is the existing Complement K, with its existing inherited manifold.
The only global path input is the explicit family of actual path classes from b.
It is not supplied automatically by local path connectivity. No identification of
π1 with the knot presentation, global bundle triviality, or family A/B/C is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)

local instance : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K

/-- Full, center-retaining SU2 bundle over the actual complement. -/
def complementPrincipalBundleCore : FiberBundleCore (Complement K) (Complement K) SU2 :=
  su2PrincipalBundleCore (complementSimplyConnectedOpenCover K) p ρ

/-- Faithful defining associated bundle on the actual complement. -/
def complementFundamentalBundleCore : VectorBundleCore ℝ (Complement K) FundamentalFiber (Complement K) :=
  fundamentalBundleCore (complementSimplyConnectedOpenCover K) p ρ

/-- Actual adjoint associated bundle, still separate from the principal SU2 object. -/
def complementAdjointBundleCore : VectorBundleCore ℝ (Complement K) su2 (Complement K) :=
  adjointBundleCore (complementSimplyConnectedOpenCover K) p ρ

instance complementFundamentalBundleCore_isContMDiff :
    (complementFundamentalBundleCore K b p ρ).IsContMDiff (𝓡 3) ∞ :=
  fundamentalBundleCore_isContMDiff _ p ρ (𝓡 3)

instance complementAdjointBundleCore_isContMDiff :
    (complementAdjointBundleCore K b p ρ).IsContMDiff (𝓡 3) ∞ :=
  adjointBundleCore_isContMDiff _ p ρ (𝓡 3)

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- The native connection on the faithful associated bundle over the actual complement. -/
def complementFundamentalConnection :
    CovariantDerivative (𝓡 3) FundamentalFiber (complementFundamentalBundleCore K b p ρ).Fiber :=
  coreChartConnection (𝓡 3) (complementFundamentalBundleCore K b p ρ)

/-- The native adjoint connection on its actual, not presumed trivial, associated bundle. -/
def complementAdjointConnection :
    CovariantDerivative (𝓡 3) su2 (complementAdjointBundleCore K b p ρ).Fiber :=
  coreChartConnection (𝓡 3) (complementAdjointBundleCore K b p ρ)

theorem complementFundamentalConnection_contMDiff :
    CovariantDerivative.ContMDiffCovariantDerivative (complementFundamentalConnection K b p ρ) ∞ :=
  coreChartConnection_contMDiff (𝓡 3) (complementFundamentalBundleCore K b p ρ)
    (fun i j _ hx => fundamentalBundleCore_eventually_eq _ p ρ i j hx)

theorem complementAdjointConnection_contMDiff :
    CovariantDerivative.ContMDiffCovariantDerivative (complementAdjointConnection K b p ρ) ∞ :=
  coreChartConnection_contMDiff (𝓡 3) (complementAdjointBundleCore K b p ρ)
    (fun i j _ hx => adjointTransition_eventually_eq _ p ρ i j hx)

/-- Actual local curvature commutator of the faithful complement connection vanishes
on every actual smooth coordinate domain lying inside one of its constructed charts. -/
theorem complementFundamentalConnection_flat
    (i : Complement K) (φ : ComplementCoordinates → Complement K)
    (σ : (x : Complement K) → (complementFundamentalBundleCore K b p ρ).Fiber x)
    (hσ : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, FundamentalFiber)) ∞
      (fun y => (⟨y, σ y⟩ : (complementFundamentalBundleCore K b p ρ).TotalSpace)))
    {W : Set ComplementCoordinates} (hW : IsOpen W)
    (hφ : ContMDiffOn 𝓘(ℝ, ComplementCoordinates) (𝓡 3) ∞ φ W)
    (hmap : MapsTo φ W ((complementFundamentalBundleCore K b p ρ).baseSet i))
    {x : ComplementCoordinates} (hx : x ∈ W) (U T : ComplementCoordinates → ComplementCoordinates)
    (hU : DifferentiableAt ℝ U x) (hT : DifferentiableAt ℝ T x) :
    fderiv ℝ (fun y => coordinateBundleDerivative (𝓡 3)
      (complementFundamentalBundleCore K b p ρ) i φ σ y (T y)) x (U x) -
    fderiv ℝ (fun y => coordinateBundleDerivative (𝓡 3)
      (complementFundamentalBundleCore K b p ρ) i φ σ y (U y)) x (T x) -
    coordinateBundleDerivative (𝓡 3) (complementFundamentalBundleCore K b p ρ)
      i φ σ x (VectorField.lieBracket ℝ U T x) = 0 :=
  coordinateBundleDerivative_flat (𝓡 3) (complementFundamentalBundleCore K b p ρ)
    (fun i j _ hx => fundamentalBundleCore_eventually_eq _ p ρ i j hx)
    i φ σ hσ hW hφ hmap hx U T hU hT

end KnotHolonomy.Dots.Development.FlatCorrespondence
