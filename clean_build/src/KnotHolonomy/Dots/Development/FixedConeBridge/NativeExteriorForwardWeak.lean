import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorWeakTests
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorWeightedPairing
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorNestedLocalization
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeSameHolonomyMaximal

/-! The genuine forward weak bridge. Every original exterior maximal pair is
tested by actual inner-cutoff compact native fields. Exact density transport
gives the real variable weak equation with U=rho*u and G=rho*chi*g, using the
actual derived outer coefficients and no support assumption on the old g. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

/-- An actual original maximal pair whose input vanishes near the knot
satisfies the actual real coordinate weak equation. The output is localized
by the inner native cutoff before the outer weighted forward map; its original
value is unrestricted. All original operator/regularity data are retained. -/
theorem nativeExterior_maximal_real_weak_pairing (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u g : H K nu)
    (hu : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ complementTubeBall K R → u p = 0)
    (hg : (u,g) ∈ (maximalHessian K hnu z₀ A hA hreg).graph) :
    RealVariableWeakPairing
      (nativeExteriorTransposePrincipal K hnu.ne' z₀
        (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt))
      (nativeExteriorTransposeZeroth K hnu.ne' z₀
        (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
        A hA hreg)
      (nativeExteriorWeightedForwardL2 K hnu.ne' z₀ hR hRt u)
      (nativeExteriorWeightedForwardL2 K hnu.ne' z₀
        (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
        (nativeExteriorPlateauL2 K nu z₀ hR hRt g)) := by
  let hr := nativeExteriorOuterRadius_pos K z₀ hR hRt
  let hrt := nativeExteriorOuterRadius_le_tube K z₀ hR hRt
  let a := nativeExteriorTransposePrincipal K hnu.ne' z₀ hr hrt
  let b := nativeExteriorTransposeZeroth K hnu.ne' z₀ hr hrt A hA hreg
  intro phi
  let v := nativeExteriorCompactCore K hnu.ne' z₀ hR hRt phi
  let Bv := compactCoreHessian K z₀ hnu A hA hreg v
  let vo := nativeExteriorCompactCore K hnu.ne' z₀ hr hrt phi
  have hleft := nativeExteriorWeightedForward_pairing K hnu.ne' z₀ hR hRt
    u (compactCoreToH K z₀ hnu Bv) hu
    (fieldCoordinates K nu z₀ (smoothNativeField K Bv.val))
    (nativeCompactCoreToH_coefficients_ae K hnu z₀ Bv)
    (realVariableFormalTranspose a b phi)
    (fun p hp => nativeExteriorCompactCore_hessian_transpose K hnu z₀ hr hR
      (nativeExteriorOuterRadius_le K z₀ hR hRt) hRt A hA hreg phi p hp)
  have hright := nativeExteriorWeightedForward_pairing K hnu.ne' z₀ hr hrt
    (nativeExteriorPlateauL2 K nu z₀ hR hRt g) (compactCoreToH K z₀ hnu vo)
    (nativeExteriorPlateauL2_zero_outer_tube K nu z₀ hR hRt g)
    (fun p => nativeExteriorPlateau K z₀ hr hrt p • phi (nativeSpatialCoordinates K z₀ p))
    (nativeExteriorCompactCore_value_ae K hnu z₀ hr hrt phi) phi
    (fun p hp => by
      rw [(nativeExteriorPlateau_one_germ K z₀ hr hrt p hp).eq_of_nhds,one_smul])
  have hvo : compactCoreToH K z₀ hnu vo =
      nativeExteriorReturnL2 K hnu.ne' z₀ hr hrt (phi.toLp 2 volume) :=
    nativeExteriorCompactField_toH K hnu z₀ hr hrt phi
  have hv : compactCoreToH K z₀ hnu v =
      nativeExteriorReturnL2 K hnu.ne' z₀ hR hRt (phi.toLp 2 volume) :=
    nativeExteriorCompactField_toH K hnu z₀ hR hRt phi
  have hpair : ⟪compactCoreToH K z₀ hnu vo,nativeExteriorPlateauL2 K nu z₀ hR hRt g⟫_ℝ =
      ⟪compactCoreToH K z₀ hnu v,g⟫_ℝ := by
    rw [hvo,hv]
    exact nativeExteriorReturnL2_inner_pairing K hnu.ne' z₀ hR hRt (phi.toLp 2 volume) g
  have hweak := (native_maximal_graph_iff_compact_core K hnu z₀ A hA hreg u g).mp hg v
  calc
    (∫ x : Spatial, ⟪realVariableFormalTranspose a b phi x,
      nativeExteriorWeightedForwardL2 K hnu.ne' z₀ hR hRt u x⟫_ℝ) =
        ⟪compactCoreToH K z₀ hnu Bv,u⟫_ℝ := hleft.2
    _ = ⟪u,compactCoreToH K z₀ hnu Bv⟫_ℝ := real_inner_comm _ _
    _ = ⟪g,compactCoreToH K z₀ hnu v⟫_ℝ := hweak.symm
    _ = ⟪compactCoreToH K z₀ hnu v,g⟫_ℝ := real_inner_comm _ _
    _ = ⟪compactCoreToH K z₀ hnu vo,nativeExteriorPlateauL2 K nu z₀ hR hRt g⟫_ℝ := hpair.symm
    _ = ∫ x : Spatial, ⟪phi x,nativeExteriorWeightedForwardL2 K hnu.ne' z₀ hr hrt
      (nativeExteriorPlateauL2 K nu z₀ hR hRt g) x⟫_ℝ := hright.2.symm

end KnotHolonomy.Dots.Development.FixedConeBridge
