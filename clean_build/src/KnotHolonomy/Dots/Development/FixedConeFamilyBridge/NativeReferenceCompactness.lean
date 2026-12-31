import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeCompactEmbedding
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeExteriorGraphCompactness
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeInnerExteriorDecomposition

/-!
# Actual compact native graph inclusion at a compatible rational reference

The proved native local H¹/Rellich construction gives the full inner radial
piece.  The genuine exterior local core equations give the exterior piece.
The exact native L² inner/exterior decomposition now proves compactness of
the original graph-value inclusion, with all physical components retained.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open SU2HilbertTrace SU2OneForm SpatialHessian

/-- Compactness of the actual complete graph-domain inclusion for the
unchanged compatible rational native reference. -/
theorem nativeReferenceRationalGraphValue_isCompact
    (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    (z₀ : Circle) (b₀ : Complement K) (q : ℚ)
    (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ)) :
    IsCompactOperator (nativeGraphValue K
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : 0 < (n : ℝ)) z₀
      (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
      (referenceConnection_contMDiff K (q : ℝ))) := by
  let hnu : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let D : Type := NativeGraphDomain K hnu z₀
    (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
    (referenceConnection_contMDiff K (q : ℝ))
  let V : D →L[ℝ] H K (n : ℝ) := nativeGraphValue K hnu z₀
    (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
    (referenceConnection_contMDiff K (q : ℝ))
  have hI : IsCompactOperator ((nativeInnerRadialL2 K (n : ℝ)).comp V) :=
    nativeReferenceRationalInnerValue_isCompact K hn ell z₀ b₀ q hcompat
  have hE : IsCompactOperator ((nativeCoreExteriorForward K hnu.ne' z₀).comp V) :=
    nativeExteriorGraphValue_isCompact K hnu z₀ (nativeInnerCutoffCoreRadius_pos K)
      (nativeInnerCoreRadius_le_tube K) (referenceConnection K (q : ℝ))
      (referenceConnection_mem_su2 K (q : ℝ)) (referenceConnection_contMDiff K (q : ℝ))
  have hR : IsCompactOperator (fun u : D => nativeCoreExteriorForward K hnu.ne' z₀ (V u) -
      nativeCoreExteriorForward K hnu.ne' z₀ (nativeInnerRadialL2 K (n : ℝ) (V u))) :=
    hE.sub (hI.clm_comp (nativeCoreExteriorForward K hnu.ne' z₀))
  have hsum : IsCompactOperator (fun u : D => nativeInnerRadialL2 K (n : ℝ) (V u) +
      nativeCoreExteriorReturn K hnu.ne' z₀
        (nativeCoreExteriorForward K hnu.ne' z₀ (V u) -
          nativeCoreExteriorForward K hnu.ne' z₀ (nativeInnerRadialL2 K (n : ℝ) (V u)))) :=
    hI.add (hR.clm_comp (nativeCoreExteriorReturn K hnu.ne' z₀))
  have heq : (V : D → H K (n : ℝ)) = fun u : D => nativeInnerRadialL2 K (n : ℝ) (V u) +
      nativeCoreExteriorReturn K hnu.ne' z₀
        (nativeCoreExteriorForward K hnu.ne' z₀ (V u) -
          nativeCoreExteriorForward K hnu.ne' z₀ (nativeInnerRadialL2 K (n : ℝ) (V u))) := by
    funext u
    exact congrArg (fun f : D →L[ℝ] H K (n : ℝ) => f u)
      (nativeInnerExterior_value K hnu.ne' z₀ V)
  rwa [← heq] at hsum

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
