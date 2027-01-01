import KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry

/-! The literal original endVector is an isomorphism. Its inverse is
used to write the original covariant Bianchi identity on the actual
product source without introducing an independent tangent realization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndVectorEquiv
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open PositiveWeightSupply NativeEndParameterGeometry

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (side : Bool) (p : UnitS3 × Completion.PositiveTime)
  (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))

def nativeProductEndVectorLinear :
    TangentSpace Completion.ambientEndModel p →L[ℝ]
      TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (ASDGeometry.inclusionDerivativeInverse G (ASDGeometry.endPoint G side p hp)).comp
    (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side) p)

theorem nativeProductEndVectorLinear_apply (v : TangentSpace Completion.ambientEndModel p) :
    nativeProductEndVectorLinear G side p hp v = ASDGeometry.endVector G side p hp v := rfl

theorem nativeProductEndVector_bijective :
    Bijective (nativeProductEndVectorLinear G side p hp) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  refine ⟨?_,actualEndVector_surjective G side p hp⟩
  intro v w hvw
  let q := ASDGeometry.endPoint G side p hp
  let L := mfderiv (𝓡 4) (𝓡 4)
    (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
  have hi : L.IsInvertible := actualComplement_inclusion_isInvertible G q
  apply (actualOpenEnd_mfderiv_bijective G side p).1
  have h := congrArg L hvw
  change L (L.inverse (mfderiv Completion.ambientEndModel (𝓡 4)
      (ASDGeometry.openEndMap (d := d) side) p v)) =
    L (L.inverse (mfderiv Completion.ambientEndModel (𝓡 4)
      (ASDGeometry.openEndMap (d := d) side) p w)) at h
  simpa only [hi.self_apply_inverse] using h

def nativeProductEndVectorEquiv :
    TangentSpace Completion.ambientEndModel p ≃L[ℝ]
      TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) :=
  (LinearEquiv.ofBijective (nativeProductEndVectorLinear G side p hp).toLinearMap
    (nativeProductEndVector_bijective G side p hp)).toContinuousLinearEquiv

theorem nativeProductEndVectorEquiv_apply (v : TangentSpace Completion.ambientEndModel p) :
    nativeProductEndVectorEquiv G side p hp v = ASDGeometry.endVector G side p hp v := rfl

theorem nativeProductEndVectorEquiv_inverse
    (X : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :
    ASDGeometry.endVector G side p hp ((nativeProductEndVectorEquiv G side p hp).symm X) = X :=
  (nativeProductEndVectorEquiv G side p hp).apply_symm_apply X

#print axioms nativeProductEndVectorEquiv_inverse

end KnotHolonomy.ContractRevision20261020.NativeProductEndVectorEquiv
