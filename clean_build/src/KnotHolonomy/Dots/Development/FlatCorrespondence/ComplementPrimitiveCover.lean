import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPrimitive
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveOverlap

/-!
# Actual primitive-torsor covering of the knot complement

The local primitives are the constructed segment integrals. Actual native
primitive identities prove local constancy of their affine differences, so the
covering is constructed from closed local coefficients without a local-constancy
certificate. No global section, exactness, or H1 conclusion is assumed here.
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
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- Actual coordinate primitive function on the base, before inverse fiber reconstruction. -/
def complementPrimitiveFunction (i : Complement K)
    (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b p ρ).Fiber x) (x : Complement K) : su2 :=
  segmentPrimitive
    (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm)
    (chartAt ComplementCoordinates i i) (complementFlatChart K i x)

/-- Actual smoothness of the constructed coordinate primitive on its chart. -/
theorem complementPrimitiveFunction_contMDiffAt (i : Complement K)
    (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b p ρ).Fiber x)
    (hB : ContDiffOn ℝ ∞
      (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) (complementFlatChart K i).target)
    (hclosed : ∀ q ∈ (complementFlatChart K i).target, ∀ u v,
      fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) q u v =
      fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
        (complementFlatChart K i).symm) q v u)
    {x : Complement K} (hx : x ∈ (complementFlatChart K i).source) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) ∞ (complementPrimitiveFunction K b p ρ i B) x := by
  have hq := segmentPrimitive_contDiffOn (complementFlatChart_target_convex K i)
    (complementFlatChart K i).open_target
    (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) hB hclosed (complementFlatChart_center_mem K i)
  have hqa := (hq (complementFlatChart K i x) ((complementFlatChart K i).map_source hx)).contDiffAt
    ((complementFlatChart K i).open_target.mem_nhds ((complementFlatChart K i).map_source hx))
  exact hqa.contMDiffAt.comp x
    ((complementFlatChart_contMDiffOn K i x hx).contMDiffAt
      ((complementFlatChart K i).open_source.mem_nhds hx))

variable (B : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
  (complementAdjointBundleCore K b p ρ).Fiber x)
  (hB : ∀ i : Complement K, ContDiffOn ℝ ∞
    (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) (complementFlatChart K i).target)
  (hclosed : ∀ (i : Complement K) q, q ∈ (complementFlatChart K i).target → ∀ u v,
    fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) q u v =
    fderiv ℝ (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B
      (complementFlatChart K i).symm) q v u)

include hB hclosed

/-- The affine shifts for the actual constructed primitives are locally constant,
proved from actual local native derivative equality. -/
theorem complementPrimitiveShift_locallyConstant (i j : Complement K) :
    IsLocallyConstant
      (fun x : ↥((complementAdjointBundleCore K b p ρ).baseSet i ∩
          (complementAdjointBundleCore K b p ρ).baseSet j) =>
        primitiveShift (complementAdjointBundleCore K b p ρ)
          (fun k => complementPrimitiveFunction K b p ρ k B) i j x.val) := by
  refine primitiveShift_locallyConstant (complementAdjointBundleCore K b p ρ)
    (fun j k _ hjk => adjointTransition_eventually_eq _ p ρ j k hjk)
    (fun k => complementPrimitiveFunction K b p ρ k B) ?_ B ?_ i j
  · intro k x hx
    exact (complementPrimitiveFunction_contMDiffAt K b p ρ k B (hB k) (hclosed k) hx).mdifferentiableAt (by simp)
  · intro k x hx
    exact complementPrimitiveSection_covariantDerivative K b p ρ k B
      ((hB k).differentiableOn (by simp)) (hclosed k) hx

/-- Actual native discrete affine bundle of local primitive corrections.
No constant-shift assumption is added: the preceding theorem supplies it. -/
def complementPrimitiveCoverCore :
    FiberBundleCore (Complement K) (Complement K) (DiscretePrimitiveFiber su2) :=
  primitiveTorsorCore (complementAdjointBundleCore K b p ρ)
    (fun i => complementPrimitiveFunction K b p ρ i B)
    (by
      intro i j
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have h := adjointTransition_eventually_eq (complementSimplyConnectedOpenCover K) p ρ i j x.property
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds h] with y hy
      exact hy)
    (complementPrimitiveShift_locallyConstant K b p ρ B hB hclosed)

/-- The actual primitive-torsor projection is an actual covering map. -/
theorem complementPrimitiveCover_isCoveringMap :
    IsCoveringMap (complementPrimitiveCoverCore K b p ρ B hB hclosed).proj :=
  FiberBundle.isCoveringMap

end KnotHolonomy.Dots.Development.FlatCorrespondence
