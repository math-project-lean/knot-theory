import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeLocalFirstRegularity
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialRellich
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeRationalInnerGraph

/-!
# Actual compactness of native local values and the full inner radial piece

The first theorem applies the proved spatial Rellich theorem to the proved
native local H¹ map.  The second assembles the actual finite longitude
cutoffs, returns through the actual arclength extension and native descent,
and proves compactness of the unchanged inner radial native graph-value map.

The global native compact inclusion is not asserted here: the actual exterior
H¹ supplier and exterior finite reconstruction must still be completed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone EuclideanDirac FixedConeBridge
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open SU2HilbertTrace SU2OneForm SpatialHessian
open KnotHolonomy.Analysis.SU2AngularConnection

attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

variable (K : Representative) {n : ℕ} (hn : n ≠ 0)
  (ell : ℕ) (z₀ : Circle) (b : Complement K) (c : Circle) {R S : ℝ}
  (hR0 : 0 < R) (hR : R ≤ innerRadius K) (hRS : R ≤ S)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (q : ℚ) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ))
  (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
  (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
    (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
  (hcollar : NativeCollarNormalForm K A (q : ℝ) beta S)
  (chi : 𝓢(Spatial, ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
  (hs : tsupport chi ⊆ tubeArclengthSpatialRegion K c R)

local notation "hnpos" => (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : 0 < (n : ℝ))
local notation "D" => NativeGraphDomain K hnpos z₀ A hA hreg

include hR0 hRS hcompat hbeta hcollar hc hs in
/-- Actual native local graph-value compactness, proved using its native
weak-equation H¹ realization and the spatial Rellich theorem. -/
theorem nativeLocalGraphCutoffValue_isCompact :
    IsCompactOperator (nativeLocalGraphCutoffValue K hn ell z₀ b c hR A hA hreg chi) := by
  have h := spatialRellich_of_fixed_support
    (nativeLocalGraphH1CLM K hn ell z₀ b c hR0 hR hRS A hA hreg
      q hcompat beta hbeta hcollar chi hc hs)
    (tsupport chi) hc
    (nativeLocalGraphH1CLM_value_support K hn ell z₀ b c hR0 hR hRS A hA hreg
      q hcompat beta hbeta hcollar chi hc hs)
  rwa [nativeLocalGraphH1CLM_value] at h

/-- Actual scalar return through the fixed source chart, independently of
the large native graph-domain type. -/
theorem nativeScalarLocalReturn
    (ht : tsupport chi ⊆ (tubeArclengthSpatialChart K c).target)
    (W : WholeRegularSourceL2 K R) :
    regularArclengthExtensionL2 K c R
      (spatialRealRecoveryL2 (schwartzL2Product (realSchwartz chi)
        (complexifyRealL2 (regularArclengthL2 K c R W)))) =
      arclengthSourceScalarMultiplier K c R chi hc ht W := by
  rw [spatialRealRecoveryL2_real_product, spatialRealRecoveryL2_complexify,
    regularArclengthExtensionL2_scalar K c R chi hc ht]

include ell b hcompat in
/-- The entire actual inner radial piece of a compatible rational-reference
native graph inclusion is compact.  The finite spatial cover, its bounded
return maps, and its exact native reconstruction are supplied explicitly. -/
theorem nativeReferenceRationalInnerValue_isCompact :
    IsCompactOperator ((nativeInnerRadialL2 K (n : ℝ)).comp
      (nativeGraphValue K hnpos z₀
        (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
        (referenceConnection_contMDiff K (q : ℝ)))) := by
  classical
  let Ar := referenceConnection K (q : ℝ)
  let hAr := referenceConnection_mem_su2 K (q : ℝ)
  let hregAr := referenceConnection_contMDiff K (q : ℝ)
  let Dr := NativeGraphDomain K hnpos z₀ Ar hAr hregAr
  let V : Dr →L[ℝ] H K (n : ℝ) := nativeGraphValue K hnpos z₀ Ar hAr hregAr
  let chiC (d : Circle) : 𝓢(Spatial, ℝ) :=
    nativeLongitudeSchwartzCutoff K (nativeInnerSourceRadial K)
      (nativeInnerSourceRadial_contDiff K) (nativeInnerSourceRadial_hasCompactSupport K) d
  have hcC (d : Circle) : HasCompactSupport (chiC d) :=
    nativeLongitudeSchwartzCutoff_hasCompactSupport K (nativeInnerSourceRadial K)
      (nativeInnerSourceRadial_contDiff K) (nativeInnerSourceRadial_hasCompactSupport K) d
  have htC (d : Circle) : tsupport (chiC d) ⊆ (tubeArclengthSpatialChart K d).target :=
    nativeLongitudeSchwartzCutoff_tsupport_target K (nativeInnerSourceRadial K)
      (nativeInnerSourceRadial_contDiff K) (nativeInnerSourceRadial_hasCompactSupport K) d
  have hrC (d : Circle) : tsupport (chiC d) ⊆ tubeArclengthSpatialRegion K d (innerRadius K) :=
    nativeLongitudeSchwartzCutoff_tsupport_region K (nativeInnerSourceRadial K)
      (nativeInnerSourceRadial_contDiff K) (nativeInnerSourceRadial_hasCompactSupport K) d
      (innerRadius K) (nativeInnerSourceRadial_support_radius K)
  let Loc (d : Circle) : Dr →L[ℝ] SpatialL2 :=
    nativeLocalGraphCutoffValue K hn ell z₀ b d (le_refl (innerRadius K)) Ar hAr hregAr (chiC d)
  have hLoc (d : Circle) : IsCompactOperator (Loc d) :=
    nativeLocalGraphCutoffValue_isCompact K hn ell z₀ b d (innerRadius_pos K)
      (le_refl (innerRadius K)) (le_refl (innerRadius K)) Ar hAr hregAr q hcompat
      0 contMDiff_const (native_reference_normalForm K (q : ℝ)) (chiC d) (hcC d) (hrC d)
  let Ret (d : Circle) : SpatialL2 →L[ℝ] H K (n : ℝ) :=
    (nativeWholeSourceDescent K hn ell z₀ b (le_refl (innerRadius K))).comp
      ((regularArclengthExtensionL2 K d (innerRadius K)).comp spatialRealRecoveryL2)
  let T (d : Circle) : Dr →L[ℝ] H K (n : ℝ) := (Ret d).comp (Loc d)
  have hT (d : Circle) : IsCompactOperator (T d) := (hLoc d).clm_comp (Ret d)
  have hpoint (d : Circle) (u : Dr) : T d u =
      nativeWholeSourceDescent K hn ell z₀ b (le_refl (innerRadius K))
        (arclengthSourceScalarMultiplier K d (innerRadius K) (chiC d) (hcC d) (htC d)
          (wholeRegularCoverL2Map K hn ell z₀ b (le_refl (innerRadius K)) (V u))) := by
    change nativeWholeSourceDescent K hn ell z₀ b (le_refl (innerRadius K))
      (regularArclengthExtensionL2 K d (innerRadius K)
        (spatialRealRecoveryL2
          (schwartzL2Product (realSchwartz (chiC d))
            (complexifyRealL2 (regularArclengthL2 K d (innerRadius K)
              (wholeRegularCoverL2Map K hn ell z₀ b (le_refl (innerRadius K)) (V u))))))) = _
    exact congrArg (nativeWholeSourceDescent K hn ell z₀ b (le_refl (innerRadius K)))
      (nativeScalarLocalReturn K d (chiC d) (hcC d) (htC d)
        (wholeRegularCoverL2Map K hn ell z₀ b (le_refl (innerRadius K)) (V u)))
  have hEq : (nativeInnerRadialL2 K (n : ℝ)).comp V =
      ∑ d ∈ nativeLongitudePartitionIndices, T d := by
    ext u : 1
    simp only [ContinuousLinearMap.comp_apply, sum_apply]
    rw [← nativeWholeSourceDescent_innerRadial K hn ell z₀ b (V u)]
    simp only [nativeRadialSourceMultiplier, sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    exact (hpoint d u).symm
  change IsCompactOperator ((nativeInnerRadialL2 K (n : ℝ)).comp V)
  rw [hEq]
  exact (compactOperator (RingHom.id ℝ) Dr (H K (n : ℝ))).sum_mem
    (fun d _ => hT d)

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
