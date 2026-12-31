import Pro002Resume.OriginalEndSmoothMap
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import Pro002V004.OriginalEndColorSmoothInverse
import Pro002Resume.OriginalEndRegionSmoothFrame
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Pro002V004.OriginalEndNativeCoordinateInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/- V004 source unit: OriginalGivenEndRegionInverse -/
noncomputable section
open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open Pro002Resume.OriginalEndSmoothMap
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace Pro002V004.OriginalGivenEndRegionInverse

variable {K : Representative} {disk : ImmersedDisk K}

/-- The inverse of the retained end chart, with the same time value viewed
in the positive cylinder. This does not choose a second physical chart. -/
def sameGivenEndRegionInverse (G : Completion.Geometry disk) (side : Bool)
    (U : TopologicalSpace.Opens (ASDGeometry.Complement G))
    (cyl : (KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥(Set.Ioi (1 : ℝ))) ≃ₜ U)
    (q : U) : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime :=
  let p := cyl.symm q
  (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)

/-- A retained chart whose values are the original end map supplies the
actual continuous inverse required by native dual tensors. Its full forward
map, time inequality, and compact-support image are exact identities. -/
theorem same_given_end_chart_has_its_actual_positive_cylinder_inverse
    (G : Completion.Geometry disk) (side : Bool)
    (U : TopologicalSpace.Opens (ASDGeometry.Complement G))
    (cyl : (KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥(Set.Ioi (1 : ℝ))) ≃ₜ U)
    (hCylinder : ∀ p, ((cyl p).val).val =
      ASDGeometry.openEndMap (K := K) (d := disk) side
        (p.1.val,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) :
    let r := sameGivenEndRegionInverse G side U cyl
    Continuous r ∧
    (∀ q, actualEndMap G side (r q) = q.val) ∧
    (∀ q, 1 < (r q).2.val) ∧
    (∀ p, r (cyl p) =
      (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) ∧
    ∀ C : Set (KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime),
      (∀ p ∈ C, 1 < p.2.val) → actualEndMap G side '' C ⊆ U := by
  intro r
  let B := KnotHolonomy.Family.KnotComplement.Complement
    (ASDGeometry.endKnot (K := K) side)
  let Time := ↥(Set.Ioi (1 : ℝ))
  let includeTime (p : B × Time) : B × ↥Completion.PositiveTime :=
    (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)
  have hContinuousInclude : Continuous includeTime := by
    exact continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk
        (fun p => lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property))
  have hForward (p : B × Time) :
      actualEndMap G side (includeTime p) = (cyl p).val := by
    apply Subtype.ext
    exact (hCylinder p).symm
  refine ⟨hContinuousInclude.comp cyl.symm.continuous,?_,?_,?_,?_⟩
  · intro q
    change actualEndMap G side (includeTime (cyl.symm q)) = q.val
    rw [hForward,cyl.apply_symm_apply]
  · intro q
    exact (cyl.symm q).2.property
  · intro p
    change includeTime (cyl.symm (cyl p)) = includeTime p
    rw [cyl.symm_apply_apply]
  · intro C hC q hq
    obtain ⟨p,hp,rfl⟩ := hq
    let p' : B × Time := (p.1,⟨p.2.val,hC p hp⟩)
    have hInclude : includeTime p' = p := by
      apply Prod.ext
      · rfl
      · exact Subtype.ext rfl
    rw [← hInclude,hForward]
    exact (cyl p').property

end Pro002V004.OriginalGivenEndRegionInverse

end -- noncomputable section for OriginalGivenEndRegionInverse

