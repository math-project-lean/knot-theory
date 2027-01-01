import SmoothGreen036
import ActualRead036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

section Dimension
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {m : ℕ} (hm : m = 4) (U : Set (NativeE m))
  (g : NativeE m → NativeE m →L[ℝ] NativeE m →L[ℝ] ℝ)
  (symm : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (pos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
  (C : W ≃ₗᵢ[ℝ] RGB)
local notation "std" d:arg => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
local notation "E" => NativeE m
local notation "O" => NativeOrdered m 1 W
local notation "TT" => W × NativeAlternating m 2 W

def regularOp {d : ℕ} (hd : d = 4) (X : Set (NativeE d))
    (L : (NativeE d → Fibre) → NativeE d → Fibre) : Prop := by
  subst d
  exact ∃ (R : Plane → Frame4) (B : ZeroMatrix), ContDiffOn ℝ ∞ (frameMap R) X ∧
    ContDiffOn ℝ ∞ B X ∧ ∀ f, ContDiffOn ℝ ∞ f X → ∀ z ∈ X,
      L f z = operate (frameSymbol primary (frameMap R)) B f z

local notation "SR" => srcFour hm U g symm pos C
local notation "TR" => tgtFour hm U g symm pos C
local notation "fr" z:arg => (fun j => unitFrameField U g symm pos (std m) j z)
theorem native_regular (hu : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hd : ∀ z ∈ U, 0 < ((std m).toMatrix (fr z)).det)
    (L : (E → Fibre) → E → Fibre)
    (P : E → (E →L[ℝ] ℝ) → O → TT)
    (hl : (∀ f, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (L f) U) ∧
      (∀ f k, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ k U →
        ∀ (c : ℝ) z, z ∈ U → L (fun y => f y + c • k y) z = L f z + c • L k z) ∧
      (∀ f k, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ k U →
        ∀ z, z ∈ U → f z = k z → fderiv ℝ f z = fderiv ℝ k z → L f z = L k z) ∧
      ∀ z ∈ U, ∀ (ξ : E →L[ℝ] ℝ) (v : Fibre),
        L (fun y => ξ (y-z) • v) z = (TR) z (P z ξ (((SR) z).symm v)))
    (hp : ∀ z ∈ U, ∀ e : Fin m → E,
      (∀ j k, g z (e j) (e k) = if j = k then 1 else 0) →
      ∀ ξ a, let t := realAlternationLinear m 2 W (firstProduct ξ a)
             P z ξ a = (-(∑ j, ξ (e j) • a ![e j]),
                Real.sqrt 2 • ((1/2 : ℝ) • (t + starFour hm g z t)))) :
    regularOp hm U L := by
  subst m
  obtain ⟨b,hb,ho⟩ := read_first U g symm pos C hu hg hd L P hl hp
  exact ⟨onFrame U g symm pos,b,(read_smooth U g symm pos C hg).1,hb,ho⟩

end Dimension
open P036OriginalTargetDensity P043ChannelMeasureTransport P043NativeChannelCores
open Geometry.GG37 P039OriginalChannelDensity
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

theorem fourOp_regular (h : positiveStar D) (i : D.atlas.Chart) :
    regularOp D.dimension_four (U i) (fourOp D i) := by
  have hs := smooth_frames D i
  refine native_regular D.dimension_four (U i) (D.metric.tensor i) (D.metric.symmetric i)
    (D.metric.positive i) (C₀ i) (D.atlas.domain_open i) (D.metric.smooth i)
    (frame_oriented D.metric i) (fourOp D i) (fun z => sym D.metric D.hodge i z)
    (native_chart_rules D.metric i D.connection D.hodge
      (fun z => (sFrame D i z).symm.toContinuousLinearMap) (tFrame D i)
      hs.2.1 hs.2.2.1 (D.reference_smooth i) (D.lc_smooth i)) ?_
  intro z hz e he ξ a
  apply Prod.ext
  · exact congrArg Neg.neg (trace_first D.metric i z hz e he ξ a)
  · let t := realAlternationLinear D.atlas.dimension 2 (D.colour i) (firstProduct ξ a)
    change Real.sqrt 2 • ((1/2 : ℝ) • (t + D.hodge.star i z t)) =
      Real.sqrt 2 • ((1/2 : ℝ) • (t + starFour D.dimension_four (D.metric.tensor i) z t))
    rw [h i z hz t]

#print axioms regularOp
#print axioms native_regular
#print axioms fourOp_regular
end Knot036.Tail
end
