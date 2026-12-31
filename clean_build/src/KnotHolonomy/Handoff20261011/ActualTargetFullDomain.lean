import KnotHolonomy.Handoff20261011.ActualTargetFullSelection
import KnotHolonomy.Handoff20261011.BirthBaselineCoefficientBounds
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeSelfAdjoint

/-!
# Literal original native operators for the fixed full actual target family

The cone integer is produced from the unchanged interval [a,3/(10*pi*m)].
Each physical parameter is the proved positive inverse inside the full signed
open family. The same selected gauge, beta and P.toBaseline are used throughout.
All operators below are the original minimal graph closure / maximal weak
adjoint on the original patched native L2 carrier. Common domain and min=max
are outputs of the actual collar construction and the proved native estimates.
No Hodge correspondence, Fredholm gap, cylinder index or CS lift is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open TargetConvention
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.Analysis.SU2AngularConnection

theorem targetBirthFrequency_eq_lower (m : ℕ) (hm : 2 ≤ m) :
    birthReferenceFrequency m = birthTargetLowerResidue m :=
  (birthTargetLowerResidue_eq_phase m hm).symm

/-- A definite integer, derived from the actual endpoints and native root gap. -/
def targetConeIndex (m : ℕ) : ℕ :=
  Nat.floor (max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m))) + 1

theorem targetConeIndex_large (m : ℕ) :
    max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) <
      (targetConeIndex m : ℝ) := by
  simpa only [targetConeIndex, Nat.cast_add, Nat.cast_one] using
    Nat.lt_floor_add_one
      (max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
        (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)))

theorem targetConeIndex_pos (m : ℕ) (hm : 2 ≤ m) : 0 < (targetConeIndex m : ℝ) := by
  have hwidth : 0 < 1 / (birthTargetUpperResidue m - birthTargetLowerResidue m) :=
    one_div_pos.mpr (sub_pos.mpr (birthTargetResidue_bounds m hm).2.1)
  exact (hwidth.trans_le (le_max_left _ _)).trans (targetConeIndex_large m)

theorem targetConeIndex_gap (m : ℕ) (hm : 2 ≤ m) :
    1 < (targetConeIndex m : ℝ) *
      boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m) := by
  have hb : birthTargetUpperResidue m < (1 : ℝ) / 2 :=
    (birthTargetResidue_bounds m hm).2.2.trans (by norm_num)
  exact (div_lt_iff₀ (boundaryGap_pos (birthTargetResidue_bounds m hm).1 hb)).mp
    ((le_max_right _ _).trans_lt (targetConeIndex_large m))

/-- The internal compatible rational point is also produced on this same cone. -/
theorem targetConeIndex_compatible_point (m : ℕ) (hm : 2 ≤ m) :
    ∃ (q : ℚ) (ell : ℕ),
      (q : ℝ) ∈ Ioo (birthTargetLowerResidue m) (birthTargetUpperResidue m) ∧
      (targetConeIndex m : ℝ) * (q : ℝ) = (ell : ℝ) := by
  have hw : 1 < (targetConeIndex m : ℝ) *
      (birthTargetUpperResidue m - birthTargetLowerResidue m) :=
    (div_lt_iff₀ (sub_pos.mpr (birthTargetResidue_bounds m hm).2.1)).mp
      ((le_max_left _ _).trans_lt (targetConeIndex_large m))
  exact integer_interval_compatible_point (targetConeIndex_pos m hm)
    (birthTargetResidue_bounds m hm).1 hw

/-- The whole original physical interval maps into the genuine full family. -/
def targetFullResidueParameter (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) : fullBirthParameterOpen m hm :=
  ⟨birthTargetParameter m hm lambda.val, fullBirthParameter_contains_target m hm (by
    rw [← birthTargetParameter_image m hm]
    exact mem_image_of_mem (birthTargetParameter m hm) lambda.property)⟩

theorem targetFullResidueParameter_frequency (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) :
    birthPhaseAngle m (targetFullResidueParameter m hm lambda).val / (2 * Real.pi) = lambda.val :=
  birthTargetParameter_residue m hm lambda.property

def targetFullResidueForm (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    TangentMatrixForm (𝓡 3) (M := Complement (targetRepresentative m)) :=
  targetFullNativeForm m hm (targetFullResidueParameter m hm lambda)

theorem targetFullResidueForm_mem_su2 (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (x : Complement (targetRepresentative m))
    (v : TangentSpace (𝓡 3) x) : targetFullResidueForm m hm lambda x v ∈ su2 :=
  targetFullNativeForm_mem_su2 m hm (targetFullResidueParameter m hm lambda) x v

theorem targetFullResidueForm_contMDiff (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) =>
        targetFullResidueForm m hm lambda z.proj z.2) :=
  targetFullNativeForm_contMDiff m hm (targetFullResidueParameter m hm lambda)

theorem targetFullResidueBeta_contMDiff (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) :
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle =>
        targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda) z.proj z.2) :=
  (targetFullNativeBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const)

theorem targetFullResidueForm_collar (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) :
    NativeCollarNormalForm (targetRepresentative m) (targetFullResidueForm m hm lambda)
      lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))
      (targetFullNativeRadius m hm) := by
  have h := targetFullNativeForm_collar m hm (targetFullResidueParameter m hm lambda)
  rw [targetFullResidueParameter_frequency m hm lambda] at h
  exact h

/-- The literal original minimal closure; its carrier has not been replaced. -/
def targetFullMinimalHessian (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    LinearPMap (RingHom.id ℝ) (H (targetRepresentative m) (targetConeIndex m : ℝ))
      (H (targetRepresentative m) (targetConeIndex m : ℝ)) :=
  minimalHessian (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)

/-- The literal original maximal weak operator on the identical native L2. -/
def targetFullMaximalHessian (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    LinearPMap (RingHom.id ℝ) (H (targetRepresentative m) (targetConeIndex m : ℝ))
      (H (targetRepresentative m) (targetConeIndex m : ℝ)) :=
  maximalHessian (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)

theorem targetFullMinimal_adjoint_eq_maximal (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    (targetFullMinimalHessian m hm z₀ lambda).adjoint = targetFullMaximalHessian m hm z₀ lambda :=
  native_minimalHessian_adjoint_eq_maximal (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)

/-- CP021's actual target consumer: the produced forms satisfy literal min=max. -/
theorem targetFullMaximal_eq_minimal (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    targetFullMaximalHessian m hm z₀ lambda = targetFullMinimalHessian m hm z₀ lambda := by
  have hb : birthTargetUpperResidue m < (1 : ℝ) / 2 :=
    (birthTargetResidue_bounds m hm).2.2.trans (by norm_num)
  exact native_collared_maximal_eq_minimal_of_integer_threshold (targetRepresentative m)
    (targetConeIndex_pos m hm) z₀ (birthTargetResidue_bounds m hm).1
    (birthTargetResidue_bounds m hm).2.1 hb (targetConeIndex_large m)
    (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda) lambda.property
    (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))
    (targetFullResidueBeta_contMDiff m hm lambda) (targetFullNativeRadius m hm)
    (targetFullNativeRadius_pos m hm) (targetFullResidueForm_collar m hm lambda)

theorem targetFullMinimal_isSelfAdjoint (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) : IsSelfAdjoint (targetFullMinimalHessian m hm z₀ lambda) :=
  LinearPMap.isSelfAdjoint_def.mpr
    ((targetFullMinimal_adjoint_eq_maximal m hm z₀ lambda).trans
      (targetFullMaximal_eq_minimal m hm z₀ lambda))

/-- The common domain is the original minimal domain of this same P.toBaseline. -/
theorem targetFullMinimal_domain_eq_baseline (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    (targetFullMinimalHessian m hm z₀ lambda).domain =
      (minimalHessian (targetRepresentative m) (targetConeIndex_pos m hm) z₀
        (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth).domain := by
  have hb : birthTargetUpperResidue m < (1 : ℝ) / 2 :=
    (birthTargetResidue_bounds m hm).2.2.trans (by norm_num)
  have hanchor : birthReferenceFrequency m ∈
      Icc (birthTargetLowerResidue m) (birthTargetUpperResidue m) := by
    rw [targetBirthFrequency_eq_lower m hm]
    exact ⟨le_rfl, (birthTargetResidue_bounds m hm).2.1.le⟩
  exact native_common_first_domain (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (targetFullResidueForm m hm lambda) (targetBaseline m hm).form
    (targetFullResidueForm_mem_su2 m hm lambda) (targetBaseline m hm).mem_su2
    (targetFullResidueForm_contMDiff m hm lambda) (targetBaseline m hm).smooth
    (birthTargetResidue_bounds m hm).1 hb lambda.property hanchor (targetConeIndex_gap m hm)
    (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda)) (targetBaseline m hm).beta
    (targetFullResidueBeta_contMDiff m hm lambda) (targetBaseline m hm).beta_smooth
    (targetFullNativeRadius m hm) (BirthBaselineCoefficientBounds.radius (targetRepresentative m))
    (targetFullNativeRadius_pos m hm) (BirthBaselineCoefficientBounds.radius_pos (targetRepresentative m))
    (targetFullResidueForm_collar m hm lambda) (BirthBaselineCoefficientBounds.baseline_collar (targetBaseline m hm))

theorem targetFullMinimal_same_domain (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda lambda' : birthTargetResidueInterval m) :
    (targetFullMinimalHessian m hm z₀ lambda).domain =
      (targetFullMinimalHessian m hm z₀ lambda').domain :=
  (targetFullMinimal_domain_eq_baseline m hm z₀ lambda).trans
    (targetFullMinimal_domain_eq_baseline m hm z₀ lambda').symm

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
