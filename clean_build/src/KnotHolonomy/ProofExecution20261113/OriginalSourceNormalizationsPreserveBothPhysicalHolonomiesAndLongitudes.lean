import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
import KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
import KnotHolonomy.ProofExecution20261021.SourceNFScalarReadbackV2
import KnotHolonomy.FullContracts20261013.BoundaryModelRetained
import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianNormalizedRealization

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900

namespace KnotHolonomy.ProofExecution20261113.OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes

theorem the_two_actual_based_collar_gauges_supply_flat_source_normal_forms_with_the_original_holonomies_and_longitudes :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
    let βR := sourceBeta m hm lam.val (targetReferenceBeta m hm lam.val)
    let βF := sourceBeta m hm lam.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lam))
    ∃ R F : FlatConnection K,
      R.val.val = (referenceB m hm lam.val).form ∧
      F.val.val = (residueB m hm lam).form ∧
      (∃ q : SU2, ∀ g : FundamentalGroup (Complement K) b,
        holonomy R b g = q * sourceReferenceModel m hm lam g * q⁻¹) ∧
      (∃ q : SU2, ∀ g : FundamentalGroup (Complement K) b,
        holonomy F b g = q * fullSourceRepresentation m hm lam g * q⁻¹) ∧
      BetaSmooth βR ∧ BetaSmooth βF ∧ 0 < r0 m hm ∧
      NativeCollarNormalForm K R.val.val lam.val βR (r0 m hm) ∧
      NativeCollarNormalForm K F.val.val lam.val βF (r0 m hm) ∧
      (∀ ν ell : ℕ, (ν : ℝ) * lam.val = (ell : ℝ) →
        BoundaryModel.NormalForm K ν ell R.val ∧ BoundaryModel.NormalForm K ν ell F.val) ∧
      ∃ (A B : FlatConnection K) (gR gF : Gauge K),
        A.val.val = (actualReference m hm lam).form ∧ B.val.val = (actualFull m hm lam).form ∧
        gR.val b = 1 ∧ gF.val b = 1 ∧ act gR A.val = R.val ∧ act gF B.val = F.val ∧
        holonomy A b = holonomy R b ∧ holonomy B b = holonomy F b := by
  intro m hm lam K b βR βF
  obtain ⟨A, B, hA, hB, hAR, hBF⟩ :=
    the_same_fixed_physical_source_reference_and_full_forms_are_flat_and_have_their_own_based_holonomy_conjugators
      m hm lam
  have based (J : FlatConnection K) (g : Gauge K) (hg : g.val b = 1) :
      ∃ T : FlatConnection K, act g J.val = T.val ∧ holonomy J b = holonomy T b := by
    let T : FlatConnection K := ⟨act g J.val, fun p =>
      (complementCurvature_manifoldGaugeTransform_eq_zero_iff K J.val.val J.val.property.1
        J.val.property.2 g.val g.property p).mpr (J.property p)⟩
    refine ⟨T, rfl, ?_⟩
    exact complementFlatHolonomy_basedGauge K J.val.val J.val.property.1 J.val.property.2 J.property
      T.val.val T.val.property.1 T.val.property.2 T.property g.val
      (g.property.mdifferentiable (by simp)) rfl b hg
  have hbR : BetaSmooth (targetReferenceBeta m hm lam.val) :=
    (targetReferenceBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const)
  have hbF : BetaSmooth (targetFullNativeBeta m hm (targetFullResidueParameter m hm lam)) :=
    targetFullResidueBeta_contMDiff m hm lam
  let gR : Gauge K := smoothGauge m hm lam.val (targetReferenceBeta m hm lam.val) hbR
  let gF : Gauge K := smoothGauge m hm lam.val
    (targetFullNativeBeta m hm (targetFullResidueParameter m hm lam)) hbF
  have hgr : gR.val b = 1 := gauge_based m hm lam.val (targetReferenceBeta m hm lam.val)
  have hgf : gF.val b = 1 := gauge_based m hm lam.val
    (targetFullNativeBeta m hm (targetFullResidueParameter m hm lam))
  obtain ⟨R, hactR, hholR⟩ := based A gR hgr
  obtain ⟨F, hactF, hholF⟩ := based B gF hgf
  have hR : R.val.val = (referenceB m hm lam.val).form := by
    rw [← hactR]
    change manifoldGaugeTransform (𝓡 3) A.val.val gR.val = _
    rw [hA] <;> rfl
  have hF : F.val.val = (residueB m hm lam).form := by
    rw [← hactF]
    change manifoldGaugeTransform (𝓡 3) B.val.val gF.val = _
    rw [hB] <;> rfl
  have hsR : BetaSmooth βR := reference_longitude_smooth m hm lam.val
  have hsF : BetaSmooth βF := residue_longitude_smooth m hm lam
  have hr : 0 < r0 m hm := (SourceOriginalCollarGaugeNormalization.radius_spec m hm).1
  have hcR : NativeCollarNormalForm K R.val.val lam.val βR (r0 m hm) := by
    rw [hR]
    exact reference_collar m hm lam.val
  have hcF : NativeCollarNormalForm K F.val.val lam.val βF (r0 m hm) := by
    rw [hF]
    exact residue_collar m hm lam
  refine ⟨R, F, hR, hF, ?_, ?_, hsR, hsF, hr, hcR, hcF, ?_,
    A, B, gR, gF, hA, hB, hgr, hgf, hactR, hactF, hholR, hholF⟩
  · rw [← hholR]
    exact hAR
  · rw [← hholF]
    exact hBF
  · intro ν ell hcompat
    let r := min (r0 m hm) (innerRadius K)
    have hp : 0 < r := lt_min hr (innerRadius_pos K)
    have hi : r ≤ innerRadius K := min_le_right _ _
    have hle : r ≤ r0 m hm := min_le_left _ _
    exact ⟨normalForm_of_nativeCollar K ν ell R.val lam.val hcompat βR hsR r hp hi
        (fun x hx => hcR x (lt_of_lt_of_le hx hle)),
      normalForm_of_nativeCollar K ν ell F.val lam.val hcompat βF hsF r hp hi
        (fun x hx => hcF x (lt_of_lt_of_le hx hle))⟩

end KnotHolonomy.ProofExecution20261113.OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
