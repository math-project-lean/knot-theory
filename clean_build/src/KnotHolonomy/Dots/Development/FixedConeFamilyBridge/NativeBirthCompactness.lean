import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeReferenceCompactness
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeCompactTransfer
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeLargeIntegerCone

/-!
# Compactness of the unchanged birth graph inclusion

The explicit integer threshold supplies an actual compatible rational point.
Its native compact inclusion is proved from actual tube and exterior analysis.
The proved bounded-ball transfer then gives the original birth inclusion.
No compactness, local regularity, or elliptic estimate is an input binder.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge KnotHolonomy.Analysis.SU2AngularConnection

/-- Compactness of the actual native birth graph inclusion under the same
proved explicit integer-cone threshold used for the native common domain. -/
theorem nativeBirthGraphValue_isCompact_of_integer_threshold
    (K : Representative) {n : ℕ} (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hlarge : max (1 / (b-a)) (1 / boundaryGap a b) < (n : ℝ)) :
    IsCompactOperator (nativeBirthGraphValue K hnu z₀ a) := by
  have hn : n ≠ 0 := by exact_mod_cast hnu.ne'
  have hw : 1 < (n : ℝ) * (b-a) :=
    (div_lt_iff₀ (sub_pos.mpr hab)).mp ((le_max_left _ _).trans_lt hlarge)
  have hg : 1 < (n : ℝ) * boundaryGap a b :=
    (div_lt_iff₀ (boundaryGap_pos ha hb)).mp ((le_max_right _ _).trans_lt hlarge)
  obtain ⟨q, ell, hq, he⟩ := integer_interval_compatible_point hnu ha hw
  let b₀ : Complement K := Classical.choice (complement_nonempty K)
  have hc : IsCompactOperator (nativeGraphValue K hnu z₀ (referenceConnection K (q : ℝ))
      (referenceConnection_mem_su2 K (q : ℝ))
      (referenceConnection_contMDiff K (q : ℝ))) :=
    nativeReferenceRationalGraphValue_isCompact K hn ell z₀ b₀ q he
  exact nativeBirthGraphValue_isCompact_of_reference K hnu z₀ ha hb
    ⟨hq.1.le, hq.2.le⟩ hg hc

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
