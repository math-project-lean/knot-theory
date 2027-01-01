import KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation

/-! The genuine negative-time portion of each original ambient seam is
the original compact collar with reversed scalar time.  Its reference
four-volume is the actual Euclidean blowdown volume, with no extra
orientation convention. These are the compact-side data needed to fix
the signs of the already retained physical end orientation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation

variable {K : Representative} (d : ImmersedDisk K)

def negativeSeamTimeOpen : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-(globalCollarWidth d)) 0,isOpen_Ioo⟩

def negativeSeamToCollar (t : negativeSeamTimeOpen d) : CollarTime (globalCollarWidth d) :=
  ⟨-t.val,neg_nonneg.mpr t.property.2.le,by linarith [t.property.1]⟩

def negativeSeamToSeam (t : negativeSeamTimeOpen d) : SeamTime d :=
  ⟨t.val,t.property.1⟩

theorem negativeSeamToCollar_contMDiff :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ (negativeSeamToCollar d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement
    (collarTime_value_isImmersionOfComplement (globalCollarWidth d))]
  refine ⟨continuous_subtype_val.neg.subtype_mk _,?_⟩
  exact (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := negativeSeamTimeOpen d)).neg

theorem negativeSeamToSeam_contMDiff :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (negativeSeamToSeam d) := by
  apply (ContMDiff.subtypeVal_comp_iff (seamTimeOpen d) _).mp
  exact contMDiff_subtype_val

def actualNegativeCoreCollar (side : Bool) (p : UnitS3 × negativeSeamTimeOpen d) : GlobalBlowup d :=
  if side then globalOuterCollar d (p.1,negativeSeamToCollar d p.2)
  else globalInnerCollar d (p.1,negativeSeamToCollar d p.2)

theorem actualNegativeCoreCollar_contMDiff (side : Bool) :
    ContMDiff ambientEndModel (𝓡∂ 4) ∞ (actualNegativeCoreCollar d side) := by
  have hc : ContMDiff ambientEndModel sphereCollarModel ∞
      (fun p : UnitS3 × negativeSeamTimeOpen d => (p.1,negativeSeamToCollar d p.2)) :=
    contMDiff_fst.prodMk ((negativeSeamToCollar_contMDiff d).comp contMDiff_snd)
  cases side with
  | false => exact (globalInnerCollar_smooth d).comp hc
  | true => exact (globalOuterCollar_smooth d).comp hc

theorem actualNegativeCoreCollar_seam (side : Bool) (p : UnitS3 × negativeSeamTimeOpen d) :
    actualSeamMap (d := d) side (p.1,negativeSeamToSeam d p.2) =
      ambientCore d (actualNegativeCoreCollar d side p) := by
  have ht : (negativeSeamToSeam d p.2).val ≤ 0 := p.2.property.2.le
  cases side <;> simp only [actualSeamMap,outerSeam,innerSeam,Bool.false_eq_true,
    if_false,if_true,dite_eq_left ht,actualNegativeCoreCollar]
  <;> rfl

theorem actualNegativeCoreCollar_outer_blowdown (p : UnitS3 × negativeSeamTimeOpen d) :
    globalBlowdown d (actualNegativeCoreCollar d true p) = (1+p.2.val) • (p.1 : E4) := by
  change (outerShellCollar d (globalSphereCollarInclusion d
    (p.1,negativeSeamToCollar d p.2)) : E4) = _
  rw [outerShellCollar_val]
  change (1-(-p.2.val)) • (p.1 : E4) = _
  rw [sub_neg_eq_add]

theorem actualNegativeCoreCollar_inner_blowdown (p : UnitS3 × negativeSeamTimeOpen d) :
    globalBlowdown d (actualNegativeCoreCollar d false p) =
      (punctureGeometry d).chart (((punctureGeometry d).radius-p.2.val) • (p.1 : E4)) := by
  change (innerShellCollar d (globalSphereCollarInclusion d
    (p.1,negativeSeamToCollar d p.2)) : E4) = _
  rw [innerShellCollar_val]
  rfl

theorem actualNegativeCoreCollar_reference_volume (side : Bool)
    (p : UnitS3 × negativeSeamTimeOpen d) :
    globalReferenceFourVolume d (actualNegativeCoreCollar d side p) =
      globalBlowdownVolume d (actualNegativeCoreCollar d side p) := by
  cases side with
  | false =>
      exact globalReferenceFourVolume_exterior d
        (globalInnerCollarExterior d (p.1,negativeSeamToCollar d p.2))
  | true =>
      exact globalReferenceFourVolume_exterior d
        (globalOuterCollarExterior d (p.1,negativeSeamToCollar d p.2))

theorem actualNegativeCoreCollar_reference_pullback (side : Bool)
    (p : UnitS3 × negativeSeamTimeOpen d)
    (v : Fin 4 → TangentSpace ambientEndModel p) :
    globalReferenceFourVolume d (actualNegativeCoreCollar d side p)
      (fun i => mfderiv ambientEndModel (𝓡∂ 4) (actualNegativeCoreCollar d side) p (v i)) =
      physicalFourVolume
        (fun i => mvfderiv ambientEndModel
          (globalBlowdown d ∘ actualNegativeCoreCollar d side) p (v i)) := by
  rw [actualNegativeCoreCollar_reference_volume]
  have hC := (actualNegativeCoreCollar_contMDiff d side p).mdifferentiableAt (by simp)
  have hB := (globalBlowdown_smooth d (actualNegativeCoreCollar d side p)).mdifferentiableAt (by simp)
  rw [mvfderiv_comp p hB hC]
  rfl

#print axioms actualNegativeCoreCollar_contMDiff
#print axioms actualNegativeCoreCollar_seam
#print axioms actualNegativeCoreCollar_outer_blowdown
#print axioms actualNegativeCoreCollar_inner_blowdown
#print axioms actualNegativeCoreCollar_reference_pullback
end KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
end
