import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorWeakTests
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorWeightedPairing
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorPlateauSupport
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeSameHolonomyMaximal
import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableGreenIdentity

/-! The genuine reverse weak bridge. A real compact coordinate graph pair is
returned by the actual reciprocal-density outer map. Its original native
maximal weak equation follows from the exact formal Green identity, tested on
every original compact native field. Output support is proved by locality. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The actual returned pair obeys every original compact native weak test.
The only local geometric input is that the smooth input support lies in the
genuine exterior where the constructed coefficient/return plateau is one. -/
theorem nativeExteriorCompact_return_mem_maximal (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : 𝓢(Spatial,RealForm))
    (hs : ∀ x, x ∈ tsupport f →
      nativeSpatialToCoordinate x ∈ nativeExteriorCoordinateSet K z₀ R) :
    (nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt (f.toLp 2 volume),
      nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt
        (realVariableSchwartzOutput (nativeExteriorTransposePrincipal K hnu.ne' z₀ hR hRt)
          (nativeExteriorTransposeZeroth K hnu.ne' z₀ hR hRt A hA hreg) f)) ∈
      (maximalHessian K hnu z₀ A hA hreg).graph := by
  let a := nativeExteriorTransposePrincipal K hnu.ne' z₀ hR hRt
  let b := nativeExteriorTransposeZeroth K hnu.ne' z₀ hR hRt A hA hreg
  have hf : ∀ᵐ x : Spatial ∂volume,
      nativeSpatialToCoordinate x ∉ nativeExteriorCoordinateSet K z₀ R → (f.toLp 2 volume) x = 0 := by
    filter_upwards [f.coeFn_toLp 2 volume] with x hx hc
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport (fun h => hc (hs x h))
  have hg : ∀ᵐ x : Spatial ∂volume,
      nativeSpatialToCoordinate x ∉ nativeExteriorCoordinateSet K z₀ R →
        realVariableSchwartzOutput a b f x = 0 := by
    filter_upwards [realVariableSchwartzOutput_zero_off_tsupport a b f] with x hx hc
    exact hx (fun h => hc (hs x h))
  apply (native_maximal_graph_iff_compact_core K hnu z₀ A hA hreg _ _).mpr
  intro w
  let Bw := compactCoreHessian K z₀ hnu A hA hreg w
  let phi := nativeCompactCoordinateSchwartz K hnu.ne' z₀ w
  have hleft := nativeExteriorWeightedReturn_pairing K hnu.ne' z₀ hR hRt
    (f.toLp 2 volume) hf (compactCoreToH K z₀ hnu Bw)
    (fieldCoordinates K nu z₀ (smoothNativeField K Bw.val))
    (nativeCompactCoreToH_coefficients_ae K hnu z₀ Bw)
    (realVariableFormalTranspose a b phi)
    (fun p hp => nativeExteriorTranspose_original_compact_test K hnu.ne' z₀ hR hRt
      A hA hreg w p hp)
  have hright := nativeExteriorWeightedReturn_pairing K hnu.ne' z₀ hR hRt
    (realVariableSchwartzOutput a b f) hg (compactCoreToH K z₀ hnu w)
    (fieldCoordinates K nu z₀ (smoothNativeField K w.val))
    (nativeCompactCoreToH_coefficients_ae K hnu z₀ w) phi
    (fun p _ => nativeCompactCoordinateSchwartz_apply K hnu.ne' z₀ w p)
  have hgreen := realVariableSchwartz_weak_pairing a b f phi
  calc
    ⟪nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt (realVariableSchwartzOutput a b f),
      compactCoreToH K z₀ hnu w⟫_ℝ =
        ⟪compactCoreToH K z₀ hnu w,
          nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt (realVariableSchwartzOutput a b f)⟫_ℝ :=
      real_inner_comm _ _
    _ = ∫ x : Spatial, ⟪phi x,realVariableSchwartzOutput a b f x⟫_ℝ := hright.2.symm
    _ = ∫ x : Spatial, ⟪realVariableFormalTranspose a b phi x,(f.toLp 2 volume) x⟫_ℝ := hgreen.symm
    _ = ⟪compactCoreToH K z₀ hnu Bw,
      nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt (f.toLp 2 volume)⟫_ℝ := hleft.2
    _ = ⟪nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt (f.toLp 2 volume),
      compactCoreToH K z₀ hnu Bw⟫_ℝ := real_inner_comm _ _

/-- The actual nested cutoff construction supplies the entire local geometric
input for every approximant supported in the inner cutoff. Both its value and
its full literal variable output use the same actual outer weighted return. -/
theorem nativeExteriorNested_compact_return_mem_maximal (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : 𝓢(Spatial,RealForm))
    (hs : tsupport f ⊆ tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt)) :
    (nativeExteriorWeightedReturnL2 K hnu.ne' z₀
      (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
      (f.toLp 2 volume),
      nativeExteriorWeightedReturnL2 K hnu.ne' z₀
        (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
        (realVariableSchwartzOutput
          (nativeExteriorTransposePrincipal K hnu.ne' z₀
            (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt))
          (nativeExteriorTransposeZeroth K hnu.ne' z₀
            (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
            A hA hreg) f)) ∈ (maximalHessian K hnu z₀ A hA hreg).graph := by
  apply nativeExteriorCompact_return_mem_maximal K hnu z₀
    (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
    A hA hreg f
  intro x hx
  exact nativeExteriorOperatorPlateau_tsupport_outer K z₀ hR hRt (hs hx)

end KnotHolonomy.Dots.Development.FixedConeBridge
