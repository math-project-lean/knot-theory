import KnotHolonomy.Handoff20261011.ActualTargetFullDomain
import KnotHolonomy.Handoff20261011.NativeGraphCompactDomainTransfer
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeBirthCompactness

/-!
# Compact graph inclusion for the full actual family and the same baseline

The integer is the already produced targetConeIndex. Compactness comes from
the original geometric native reference theorem and the actual domain
identities. Both the family graph and P.toBaseline graph remain literal native
minimal graphs on the same L2 carrier. No compactness, Hodge or kernel-dimension
conclusion is taken as an input. No uniform spectral-gap claim is made here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open TargetConvention
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.Analysis.SU2AngularConnection
open NativeGraphCompactDomainTransfer

/-- The whole actual family has the original reference domain on this cone. -/
theorem targetFullMinimal_domain_eq_reference (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    (targetFullMinimalHessian m hm z₀ lambda).domain =
      (minimalHessian (targetRepresentative m) (targetConeIndex_pos m hm) z₀
        (referenceConnection (targetRepresentative m) (birthTargetLowerResidue m))
        (referenceConnection_mem_su2 (targetRepresentative m) (birthTargetLowerResidue m))
        (referenceConnection_contMDiff (targetRepresentative m) (birthTargetLowerResidue m))).domain := by
  have hb : birthTargetUpperResidue m < (1 : ℝ) / 2 :=
    (birthTargetResidue_bounds m hm).2.2.trans (by norm_num)
  exact (native_birth_minimal_domain_eq (targetRepresentative m)
    (targetConeIndex_pos m hm) z₀ (birthTargetResidue_bounds m hm).1 hb
    lambda.property (targetConeIndex_gap m hm)
    (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)
    (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))
    (targetFullResidueBeta_contMDiff m hm lambda) (targetFullNativeRadius m hm)
    (targetFullNativeRadius_pos m hm) (targetFullResidueForm_collar m hm lambda)).symm

/-- Compactness of each actual full-family graph inclusion, proved on the
literal original native Hilbert carrier with the arbitrary produced full beta. -/
theorem targetFullGraphValue_isCompact (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    IsCompactOperator (nativeGraphValue (targetRepresentative m)
      (targetConeIndex_pos m hm) z₀ (targetFullResidueForm m hm lambda)
      (targetFullResidueForm_mem_su2 m hm lambda)
      (targetFullResidueForm_contMDiff m hm lambda)) := by
  have hb : birthTargetUpperResidue m < (1 : ℝ) / 2 :=
    (birthTargetResidue_bounds m hm).2.2.trans (by norm_num)
  have hc := nativeBirthGraphValue_isCompact_of_integer_threshold
    (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (birthTargetResidue_bounds m hm).1 (birthTargetResidue_bounds m hm).2.1 hb
    (targetConeIndex_large m)
  exact nativeGraphValue_compact_of_domain_le (targetRepresentative m)
    (targetConeIndex_pos m hm) z₀
    (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)
    (referenceConnection (targetRepresentative m) (birthTargetLowerResidue m))
    (referenceConnection_mem_su2 (targetRepresentative m) (birthTargetLowerResidue m))
    (referenceConnection_contMDiff (targetRepresentative m) (birthTargetLowerResidue m))
    (targetFullMinimal_domain_eq_reference m hm z₀ lambda).le hc

/-- Compactness also holds for the graph of the same actual P.toBaseline,
using the already proved equality to the physical lower-endpoint domain. -/
theorem targetBaselineGraphValue_isCompact (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) :
    IsCompactOperator (nativeGraphValue (targetRepresentative m)
      (targetConeIndex_pos m hm) z₀ (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth) := by
  let lambda : birthTargetResidueInterval m :=
    ⟨birthTargetLowerResidue m, le_rfl, (birthTargetResidue_bounds m hm).2.1.le⟩
  exact nativeGraphValue_compact_of_domain_le (targetRepresentative m)
    (targetConeIndex_pos m hm) z₀ (targetBaseline m hm).form
    (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
    (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)
    (targetFullMinimal_domain_eq_baseline m hm z₀ lambda).symm.le
    (targetFullGraphValue_isCompact m hm z₀ lambda)

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
