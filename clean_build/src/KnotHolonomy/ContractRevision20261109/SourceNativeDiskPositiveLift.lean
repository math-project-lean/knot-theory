import KnotHolonomy.ContractRevision20261109.SourceNativeDiskWinding

/-! The literal positive native meridian lift stays in the SAME bounded
disk, and its endpoint is multiplication by exp(+2*pi*i/n). -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceNativeDiskPositiveLift
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceActualCapNativeCoverTransition SourceNativeAngleCoverDeck SourceFiniteFourier
open SourceNativePositiveMeridianLift SourceNativeNormalRadial
open SourceNativeProductAngleCover SourceNativeDiskRadial

theorem nativeDiskPositiveRotation_ne_zero (n : ℕ) {r : ℝ} (v : puncturedNativeDisk r) :
    nativeNormalRotation (deckRoot n) v.val≠0 := by
  intro h
  have hn := nativeNormalRotation_norm (deckRoot n) (positiveDeckRoot_norm n) v.val
  rw [h,norm_zero] at hn
  exact (norm_ne_zero_iff.mpr v.property.1) hn.symm

def nativeDiskPositiveDeck (n : ℕ) (r : ℝ) : C(puncturedNativeDisk r,puncturedNativeDisk r) where
  toFun v := ⟨nativeNormalRotation (deckRoot n) v.val,nativeDiskPositiveRotation_ne_zero n v,
    by rw [nativeNormalRotation_norm _ (positiveDeckRoot_norm n)];exact v.property.2⟩
  continuous_toFun := (Complex.orthonormalBasisOneI.repr.continuous.comp
    (continuous_const.mul (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      continuous_subtype_val))).subtype_mk _

theorem nativeDiskPositiveDeck_cover (n : ℕ) (hn : 0<n) (r : ℝ) (v : puncturedNativeDisk r) :
    nativeDiskCover n r (nativeDiskPositiveDeck n r v)=nativeDiskCover n r v := by
  apply Subtype.ext
  change coverMap n (nativeNormalRotation (deckRoot n) v.val)=coverMap n v.val
  rw [actualAngleCover_native_rotation n _ (positiveDeckRoot_norm n),
    (deckRoot_isPrimitiveRoot hn).pow_eq_one,nativeNormalRotation_one]

def nativeDiskPositiveLiftPath (n : ℕ) {r : ℝ} (v : puncturedNativeDisk r) :
    Path v (nativeDiskPositiveDeck n r v) where
  toFun t := ⟨nativePositiveMeridianLift n v.val t,
    nativePositiveMeridianLift_nonzero n v.val v.property.1 t,
    by change ‖nativePositiveLiftValue n v.val t.val‖<r
       rw [nativePositiveLiftValue_norm];exact v.property.2⟩
  continuous_toFun := (nativePositiveMeridianLift n v.val).continuous.subtype_mk _
  source' := Subtype.ext (nativePositiveMeridianLift n v.val).source
  target' := Subtype.ext (nativePositiveMeridianLift n v.val).target

theorem nativeDiskPositiveLiftPath_projection (n : ℕ) (hn : 0<n) {r : ℝ}
    (v : puncturedNativeDisk r) (t : unitInterval) :
    nativeDiskCover n r (nativeDiskPositiveLiftPath n v t)=
      nativeDiskCircleSection (nativeDiskCover n r v) (positiveLoop t) := by
  apply Subtype.ext
  exact (nativePositiveMeridianLift_projection n hn v.val t).trans
    (nativeCircleSection_positive_value (nativeDiskInclude r (nativeDiskCover n r v)) t).symm

#print axioms nativeDiskPositiveDeck_cover
#print axioms nativeDiskPositiveLiftPath
#print axioms nativeDiskPositiveLiftPath_projection
end KnotHolonomy.ContractRevision20261109.SourceNativeDiskPositiveLift
