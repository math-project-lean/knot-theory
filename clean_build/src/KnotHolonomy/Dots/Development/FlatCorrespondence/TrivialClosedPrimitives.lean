import KnotHolonomy.Dots.Development.FlatCorrespondence.ZeroConnectionReconstruction

/-! The existing actual segment primitives at trivial holonomy have literal
native derivative equal to the supplied closed form. All local regularity and
closedness inputs are derived from the native smooth closed-form carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)
local instance trivialPrimitiveComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
variable (B : complementClosedOneForms K b p ρ)

/-- Smoothness of the actual existing local segment primitive follows from the
native smooth carrier and its genuine native closedness. -/
theorem closedPrimitive_contMDiffAt (i : Complement K) {x : Complement K}
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) ∞ (complementPrimitiveFunction K b p ρ i B.val) x := by
  let hC := complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ B.val B.val.contMDiff
  let hS := complementNativeClosed_coordinateSymmetry K b p ρ B.val hC
    ((nativeSmoothOneForm_evaluation_contMDiff B.val).mdifferentiable (by simp))
    (complementClosedOneForm_native_closed K b p ρ B)
  exact complementPrimitiveFunction_contMDiffAt K b p ρ i B.val (hC i) (hS i) hx

/-- At a literally trivial representation the actual native coordinate changes
are identity bounded maps, for every supplied actual path-frame loop. -/
theorem trivialAdjointBundle_coordChange (hρ : ρ = 1) (i j : Complement K) (x : Complement K) :
    (complementAdjointBundleCore K b p ρ).coordChange i j x = ContinuousLinearMap.id ℝ su2 := by
  apply ContinuousLinearMap.ext
  intro v
  change adjointLinear (ρ _) v = v
  have hg (g : FundamentalGroup (Complement K) b) : ρ g = 1 := by rw [hρ]; rfl
  rw [hg, adjointLinear_one]
  rfl

/-- The existing primitive's native differential is the literal one-form value,
with the identity transition proved rather than a trivialization assumed. -/
theorem trivialClosedPrimitive_derivative (hρ : ρ = 1) (i : Complement K) {x : Complement K}
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    mvfderiv (𝓡 3) (complementPrimitiveFunction K b p ρ i B.val) x = B.val x := by
  let Z := complementAdjointBundleCore K b p ρ
  let hC := complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ B.val B.val.contMDiff
  let hS := complementNativeClosed_coordinateSymmetry K b p ρ B.val hC
    ((nativeSmoothOneForm_evaluation_contMDiff B.val).mdifferentiable (by simp))
    (complementClosedOneForm_native_closed K b p ρ B)
  have he := complementPrimitiveSection_covariantDerivative K b p ρ i B.val
    ((hC i).differentiableOn (by simp)) (hS i) hx
  change coreChartConnection (𝓡 3) Z
    (sectionFromCoordinate Z i (complementPrimitiveFunction K b p ρ i B.val)) x = B.val x at he
  rw [coreChartConnection_fromCoordinate (𝓡 3) Z
    (fun j k _ hjk => adjointTransition_eventually_eq _ p ρ j k hjk) i _ hx
    ((closedPrimitive_contMDiffAt K b p ρ B i hx).mdifferentiableAt (by simp))] at he
  rw [trivialAdjointBundle_coordChange K b p ρ hρ, ContinuousLinearMap.id_comp] at he
  exact he

end KnotHolonomy.Dots.Development.FlatCorrespondence
