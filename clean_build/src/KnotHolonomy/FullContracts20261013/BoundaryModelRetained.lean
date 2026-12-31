import KnotHolonomy.FullContracts20261013.BoundaryModel
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularLongitudeCoefficient
import KnotHolonomy.Handoff20261011.NativeCollarFromSource
import KnotHolonomy.Handoff20261011.ActualTargetBirthConsumer

/-!
Small adapters from the already proved native collar formula to the exact model
boundary predicate. The target connection is the retained R_lambda itself, with
its complete targetReferenceBeta. No new collar, gauge fixing, flatness or
orbifold regularity theorem is assumed or re-proved here. This does not assert
that every completed critical class has such a representative.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone ReferenceConnection FlatCorrespondence
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention

/-- The original smooth collar identity supplies the exact model predicate;
its entire longitudinal covector is evaluated on the true unit longitude. -/
theorem normalForm_of_nativeCollar (K : Representative) (nu ell : ℕ)
    (A : Connection K) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (radius : ℝ) (hradius : 0 < radius) (hinner : radius ≤ innerRadius K)
    (hcollar : NativeCollarNormalForm K A.val omega beta radius) :
    BoundaryModel.NormalForm K nu ell A := by
  refine ⟨radius, hradius, hinner,
    (fun x : Source => regularLongitudeCoefficient K beta x.1),
    (regularLongitudeCoefficient_contMDiff K beta hbeta).comp contMDiff_fst,
    (fun _ => rfl), ?_⟩
  intro x hx i
  rw [nativeRegularMatrix_collar_compatible K nu ell A.val omega hcompat beta
    radius hcollar x hx, nativeTubeCartesianFrame_inclusion,
    show BoundaryModel.generator = KnotHolonomy.Analysis.SU2AngularConnection.H from rfl]
  fin_cases i <;> simp [tubeCartesianSourceFrame, regularLongitudeCoefficient]

/-- The exact retained real-residue reference as the existing smooth SU(2)
connection carrier. Its physical form is definitionally targetReferenceForm. -/
def retainedReference (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    Connection (targetRepresentative m) :=
  ⟨targetReferenceForm m hm omega,
    targetReferenceForm_mem_su2 m hm omega, targetReferenceForm_contMDiff m hm omega⟩

/-- Literal longitude coefficient of the retained R_lambda, including its
original true-speed normalization and complete beta. -/
def retainedLongitude (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (x : Source) : ℝ :=
  regularLongitudeCoefficient (targetRepresentative m) (targetReferenceBeta m hm omega) x.1

/-- The already constructed smaller source collar is transported by the
existing source-to-native adapter, without a fresh normal-form proof. -/
theorem retainedReference_nativeCollar (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    NativeCollarNormalForm (targetRepresentative m) (retainedReference m hm omega).val
      omega (targetReferenceBeta m hm omega)
      (nativeCollarCommonRadius (targetRepresentative m)
        (collarExtensionInnerRadius (targetRepresentative m))) := by
  exact nativeCollarNormalForm_of_sourcePullback (targetRepresentative m)
    (targetReferenceForm m hm omega) omega (targetReferenceBeta m hm omega)
    (collarExtensionInnerRadius (targetRepresentative m))
    (nativeCollarCommonRadius (targetRepresentative m)
      (collarExtensionInnerRadius (targetRepresentative m)))
    (nativeCollarCommonRadius_le_inner _ _) (nativeCollarCommonRadius_le_source _ _)
    (targetReferenceForm_smaller_collar m hm omega)

/-- At the same compatible rational cover, the literal retained R_lambda is a
model boundary representative. This theorem does not replace it by raw Theta. -/
theorem retainedReference_normalForm (m : ℕ) (hm : 2 ≤ m)
    (nu ell : ℕ) (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    BoundaryModel.NormalForm (targetRepresentative m) nu ell
      (retainedReference m hm omega) := by
  refine normalForm_of_nativeCollar (targetRepresentative m) nu ell
    (retainedReference m hm omega) omega hcompat (targetReferenceBeta m hm omega) ?_
    (nativeCollarCommonRadius (targetRepresentative m)
      (collarExtensionInnerRadius (targetRepresentative m)))
    (nativeCollarCommonRadius_pos (targetRepresentative m) _
      (collarExtensionInnerRadius_pos (targetRepresentative m)))
    (nativeCollarCommonRadius_le_inner _ _)
    (retainedReference_nativeCollar m hm omega)
  exact (targetReferenceBeta_joint_contMDiff m hm).comp
    (contMDiff_id.prodMk contMDiff_const)

/-- Explicit coefficient identity: the longitude output is the complete retained
beta evaluated on the original true-speed unit tangent, and is not set to zero. -/
theorem retainedReference_regular_coefficients (m : ℕ) (hm : 2 ≤ m)
    (nu ell : ℕ) (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))
    (x : nativeTubeSourceOpen (targetRepresentative m))
    (hx : ‖x.val.2‖ < nativeCollarCommonRadius (targetRepresentative m)
      (collarExtensionInnerRadius (targetRepresentative m))) (i : Fin 3) :
    nativeRegularMatrix (targetRepresentative m) nu ell (retainedReference m hm omega).val
      x (nativeTubeCartesianFrame (targetRepresentative m) x i) =
      if i = 0 then retainedLongitude m hm omega x.val • BoundaryModel.generator else 0 := by
  rw [nativeRegularMatrix_collar_compatible (targetRepresentative m) nu ell
    (retainedReference m hm omega).val omega hcompat (targetReferenceBeta m hm omega)
    _ (retainedReference_nativeCollar m hm omega) x hx, nativeTubeCartesianFrame_inclusion,
    show BoundaryModel.generator = KnotHolonomy.Analysis.SU2AngularConnection.H from rfl]
  fin_cases i <;>
    simp [tubeCartesianSourceFrame, retainedLongitude, regularLongitudeCoefficient]

end KnotHolonomy.FullContracts20261013.BoundaryModelRetained
