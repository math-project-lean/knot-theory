import K036ExplicitApplication
import FastBound
import ChartConnection
import KadFrame
import EraseColour
import CapSelectedZero
import LocalDensity

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11000

open Set Filter Topology MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness NativeFiniteJets

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "Q" => w.Q
local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "g" => w.Q.D8.metric

open Gaussian
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (N).D28.native


open P026Connection P030Original

local notation "cc" => chartConnection x d n S hS hAb pos anchor hn w hR


local notation "RF" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "den" => P044NativeKad.chartDensity x d n S hS hAb pos anchor hn w.Q hR
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn w.Q

private theorem patch_integrate (U : Set Plane) (R : Plane → Frame4)
    (φ : Plane → ℝ) (a : FirstMatrix) (B b : ZeroMatrix)
    (r : GaussianAtlas U R φ a B) (r₀ : GaussianAtlas U R φ a b)
    (E σ q : Plane → ℝ) (t : ℝ)
    (hσ : ∀ y ∈ U, t * volumeFactor (R y) = σ y)
    (hq : ∀ y ∈ U, q y = E y)
    (hk : ∀ y ∈ U, φ y ≠ 0 →
      r.pointCoefficient y 4 - r₀.pointCoefficient y 4 = 8 * q y) :
    t * r.coeff 4 - t * r₀.coeff 4 = 8 * ∫ y in U, φ y ^ 2 * (σ y * E y) := by
  refine r.relative_open r₀ 4 E σ t hσ (fun y hy => ?_)
  have hU := r.win.inU (r.win.inV (subset_tsupport φ hy))
  exact (hk y hU hy).trans (congrArg (fun v : ℝ => 8 * v) (hq y hU))

private theorem patch_transport (U : Set Plane) (R : Plane → Frame4)
    (φ : Plane → ℝ) (a : FirstMatrix) (B b b₀ : ZeroMatrix)
    (t rhs : ℝ) (he : B = b)
    (h : ∀ r : GaussianAtlas U R φ a B, ∀ r₀ : GaussianAtlas U R φ a b₀,
      t * r.coeff 4 - t * r₀.coeff 4 = rhs)
    (r : GaussianAtlas U R φ a b) (r₀ : GaussianAtlas U R φ a b₀) :
    t * r.coeff 4 - t * r₀.coeff 4 = rhs := by
  subst b
  exact h r r₀

theorem patch_density (i : (A).Chart) (a : FirstMatrix) (b : ZeroMatrix)
    (φ : Plane → ℝ)
    (ha : regularSpin a b ((A).domain i))
    (hnorm : ∀ z ∈ (A).domain i, ∀ j v, changeA a ((RF) i z) z j 0 v =
      P046.SymbolMatrix.asdEuclidean (Pi.single j (1:ℝ)) v)
    (r : GaussianAtlas ((A).domain i) ((RF) i) φ a (coupled a b (originalForm ((cc) i))))
    (r₀ : GaussianAtlas ((A).domain i) ((RF) i) φ a b) :
    (((A).order i : ℝ)⁻¹) * r.coeff 4 - (((A).order i : ℝ)⁻¹) * r₀.coeff 4 =
      8 * ∫ z in (A).domain i, φ z ^ 2 * ((ρ) i z * (den) i z) := by
  have hgood := connection_good x d n S hS hAb pos anchor hn w hR i
  let q := fun y : Plane => (1 / (8 * Real.pi ^ 2)) *
    quarterCurvatureSix x d n S hS hAb pos anchor hn w.Q hR i y
      (P038Geometry.actualTangentFrame (g) i y)
  k036_bind patch_integrate from_slots
    [((A).domain i), ((RF) i), φ, a, coupled a b (originalForm ((cc) i)), b,
     r, r₀, ((den) i), ((ρ) i), q, (((A).order i : ℝ)⁻¹),
     (fun (y : Plane) (hy : y ∈ (A).domain i) =>
       (actual_jacobian x d n S anchor hn w.Q i y hy).2.2.2),
     quarter_frame x d n S hS hAb pos anchor hn w.Q hR i,
     (fun (y : Plane) (hU : y ∈ (A).domain i) (hy : φ y ≠ 0) =>
       k036_call (@local_density.{u} x d n S hS hAb pos anchor hn w.Q hR i y)
         [P038Geometry.actualTangentFrame (g) i y, colourBasis ((clr) i),
          ((A).domain i), ((RF) i), φ, a, b, ((cc) i), r, r₀, ha,
          hgood.1, hgood.2, hnorm, hy,
          chart_six x d n S hS hAb pos anchor hn w hR i y hU])]

theorem patch_density_eq (i : (A).Chart) (a : FirstMatrix) (b b₀ : ZeroMatrix)
    (φ : Plane → ℝ) (he : coupled a b₀ (originalForm ((cc) i)) = b)
    (ha : regularSpin a b₀ ((A).domain i))
    (hnorm : ∀ z ∈ (A).domain i, ∀ j v, changeA a ((RF) i z) z j 0 v =
      P046.SymbolMatrix.asdEuclidean (Pi.single j (1:ℝ)) v)
    (r : GaussianAtlas ((A).domain i) ((RF) i) φ a b)
    (r₀ : GaussianAtlas ((A).domain i) ((RF) i) φ a b₀) :
    (((A).order i : ℝ)⁻¹) * r.coeff 4 - (((A).order i : ℝ)⁻¹) * r₀.coeff 4 =
      8 * ∫ z in (A).domain i, φ z ^ 2 * ((ρ) i z * (den) i z) := by
  k036_bind patch_transport from_slots
    [((A).domain i), ((RF) i), φ, a, coupled a b₀ (originalForm ((cc) i)), b, b₀,
     (((A).order i : ℝ)⁻¹), (8 * ∫ z in (A).domain i, φ z ^ 2 * ((ρ) i z * (den) i z)),
     he, patch_density x d n S hS hAb pos anchor hn w hR i a b₀ φ ha hnorm, r, r₀]
#print axioms patch_density
#print axioms patch_density_eq
end Knot036.Chart
end
