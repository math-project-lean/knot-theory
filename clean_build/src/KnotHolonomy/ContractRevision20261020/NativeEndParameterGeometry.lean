import KnotHolonomy.ContractRevision20261020.NativeEndFrameRegularity
import KnotHolonomy.ContractRevision20261020.NativeFlatBoundaryCurvature

/-! The literal inverse parameter and boundary projection of an original
physical end. All totalizations agree with these maps on the same open
end, and their derivatives give the endVector/endSpatialVector of the
unchanged contract. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.FullContracts20261013
open PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def physicalEndOpen (side : Bool) : TopologicalSpace.Opens (ASDGeometry.Complement G) :=
  ⟨{q | q.val ∈ actualEndOpen G side},
    (actualEndOpen G side).isOpen.preimage continuous_subtype_val⟩

def physicalEndAmbientPoint (side : Bool) (q : physicalEndOpen G side) : actualEndOpen G side :=
  ⟨q.val.val,q.property⟩

def physicalEndParameter (side : Bool) (q : physicalEndOpen G side) :
    UnitS3 × Completion.PositiveTime :=
  (actualEndHomeomorph G side).symm (physicalEndAmbientPoint G side q)

theorem physicalEndParameter_base (side : Bool) (q : physicalEndOpen G side) :
    ASDGeometry.openEndMap (d := d) side (physicalEndParameter G side q) = q.val.val :=
  actualEndHomeomorph_apply_symm_val G side (physicalEndAmbientPoint G side q)

theorem physicalEndParameter_offAxis (side : Bool) (q : physicalEndOpen G side) :
    ASDGeometry.openEndMap (d := d) side (physicalEndParameter G side q) ∉
      range (Completion.surfaceMap d) := by
  rw [physicalEndParameter_base G side q]
  exact q.val.property

def physicalEndBoundary (side : Bool) (q : physicalEndOpen G side) :
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) :=
  ASDGeometry.endBoundaryPoint G side (physicalEndParameter G side q)
    (physicalEndParameter_offAxis G side q)

theorem physicalEndParameter_contMDiff (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) Completion.ambientEndModel ∞ (physicalEndParameter G side) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (actualEndHomeomorph_symm_contMDiff G side).comp
  apply (ContMDiff.subtypeVal_comp_iff (actualEndOpen G side)
    (physicalEndAmbientPoint G side)).mp
  exact (actualComplement_inclusion_contMDiff G).comp contMDiff_subtype_val

theorem physicalEndBoundary_contMDiff (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 3) ∞ (physicalEndBoundary G side) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff
    (KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K := K) side))
    (physicalEndBoundary G side)).mp
  exact contMDiff_fst.comp (physicalEndParameter_contMDiff G side)

def physicalEndRetraction (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) : physicalEndOpen G side := by
  classical
  exact if hq : q ∈ physicalEndOpen G side then ⟨q,hq⟩ else anchor

theorem physicalEndRetraction_val (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    (physicalEndRetraction G side anchor q).val = q := by
  have hq' : q ∈ physicalEndOpen G side := hq
  simp only [physicalEndRetraction, dif_pos hq']

theorem physicalEndRetraction_contMDiffAt (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (physicalEndRetraction G side anchor) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiffAt.subtypeVal_comp_iff (physicalEndOpen G side)
    (physicalEndRetraction G side anchor) q).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [(physicalEndOpen G side).isOpen.mem_nhds hq] with p hp
  exact physicalEndRetraction_val G side anchor p hp

def endParameter (side : Bool) (anchor : physicalEndOpen G side) :
    ASDGeometry.Complement G → UnitS3 × Completion.PositiveTime :=
  physicalEndParameter G side ∘ physicalEndRetraction G side anchor

def endBoundary (side : Bool) (anchor : physicalEndOpen G side) :
    ASDGeometry.Complement G →
      KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) :=
  physicalEndBoundary G side ∘ physicalEndRetraction G side anchor

theorem endParameter_contMDiffAt (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ (endParameter G side anchor) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (physicalEndParameter_contMDiff G side).contMDiffAt.comp q
    (physicalEndRetraction_contMDiffAt G side anchor q hq)

theorem endBoundary_contMDiffAt (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 3) ∞ (endBoundary G side anchor) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (physicalEndBoundary_contMDiff G side).contMDiffAt.comp q
    (physicalEndRetraction_contMDiffAt G side anchor q hq)

theorem endParameter_base (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    ASDGeometry.openEndMap (d := d) side (endParameter G side anchor q) = q.val := by
  rw [endParameter, Function.comp_apply, physicalEndParameter_base,
    physicalEndRetraction_val G side anchor q hq]

theorem endParameter_offAxis (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    ASDGeometry.openEndMap (d := d) side (endParameter G side anchor q) ∉
      range (Completion.surfaceMap d) := by
  rw [endParameter_base G side anchor q hq]
  exact q.property

theorem endPoint_endParameter (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    ASDGeometry.endPoint G side (endParameter G side anchor q)
      (endParameter_offAxis G side anchor q hq) = q :=
  Subtype.ext (endParameter_base G side anchor q hq)

theorem endBoundary_eq (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    endBoundary G side anchor q = ASDGeometry.endBoundaryPoint G side
      (endParameter G side anchor q) (endParameter_offAxis G side anchor q hq) := rfl

theorem endParameter_time (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    (endParameter G side anchor q).2.val = actualAttachedTime d q.val := by
  rw [← endParameter_base G side anchor q hq]
  exact (actualAttachedTime_openEnd_all d side (endParameter G side anchor q)).symm

/-- Differentiating the actual inverse end map recovers every original
physical tangent vector through the precise original endVector. -/
theorem endParameter_mfderiv_endVector (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (X : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDGeometry.endVector G side (endParameter G side anchor q)
      (endParameter_offAxis G side anchor q hq)
      (mfderiv (𝓡 4) Completion.ambientEndModel (endParameter G side anchor) q X) = X := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have he : ASDGeometry.openEndMap (d := d) side ∘ endParameter G side anchor =ᶠ[𝓝 q]
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) := by
    filter_upwards [(physicalEndOpen G side).isOpen.mem_nhds hq] with p hp
    exact endParameter_base G side anchor p hp
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have hp := (endParameter_contMDiffAt G side anchor q hq).mdifferentiableAt (by simp)
  have ho := ((actualOpenEnd_isImmersion G side).contMDiff
    (endParameter G side anchor q)).mdifferentiableAt (by simp)
  rw [mfderiv_comp q ho hp] at hd
  have hv := congrArg (fun L => L X) hd
  change mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side)
      (endParameter G side anchor q)
      (mfderiv (𝓡 4) Completion.ambientEndModel (endParameter G side anchor) q X) =
    mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q X at hv
  have hi := actualComplement_inclusion_isInvertible G q
  change ASDGeometry.inclusionDerivativeInverse G
      (ASDGeometry.endPoint G side (endParameter G side anchor q)
        (endParameter_offAxis G side anchor q hq))
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side)
        (endParameter G side anchor q)
        (mfderiv (𝓡 4) Completion.ambientEndModel (endParameter G side anchor) q X)) = X
  rw [endPoint_endParameter G side anchor q hq, hv]
  exact hi.inverse_apply_self X

/-- The inclusion into the original knot complement has the original
restricted-chart derivative and hence the genuine continuous inverse. -/
theorem boundaryInclusion_isInvertible (L : Representative)
    (p : KnotHolonomy.Family.KnotComplement.Complement L) :
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3) p).IsInvertible := by
  have hm := ((contMDiff_subtype_val (I := 𝓡 3)
    (U := KnotHolonomy.Family.KnotComplement.complementOpen L)
    (n := ∞)) p).mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt (𝓡 3) (𝓡 3) p
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3) =ᶠ[
        𝓝 ((extChartAt (𝓡 3) p) p)] id := by
    change (fun z : Model 3 => (chartAt (Model 3) p)
      ((chartAt (Model 3) p).symm z)) =ᶠ[𝓝 ((chartAt (Model 3) p) p)] id
    have ht := (chartAt (Model 3) p).map_source (mem_chart_source (Model 3) p)
    filter_upwards [(chartAt (Model 3) p).open_target.mem_nhds ht] with z hz
    exact (chartAt (Model 3) p).right_inv hz
  have hd : fderivWithin ℝ
      (writtenInExtChartAt (𝓡 3) (𝓡 3) p
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3)) (range (𝓡 3))
          ((extChartAt (𝓡 3) p) p) = ContinuousLinearMap.id ℝ (Model 3) := by
    rw [show range (𝓡 3) = univ by simp, fderivWithin_univ, hw.fderiv_eq, fderiv_id]
  refine ⟨(tangentSpaceCastModel (𝓡 3) p).trans
    (tangentSpaceCastModel (𝓡 3) p.val).symm, ?_⟩
  unfold mfderiv
  rw [ite_eq_left hm, hd]
  ext v
  rfl

/-- The physical boundary projection differentiates to exactly the
endSpatialVector specified in the original EndReferenceCondition. -/
theorem endBoundary_mfderiv_endSpatialVector (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (X : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDGeometry.endSpatialVector G side (endParameter G side anchor q)
      (endParameter_offAxis G side anchor q hq)
      (mfderiv (𝓡 4) Completion.ambientEndModel (endParameter G side anchor) q X) =
        mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) q X := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hb := (endBoundary_contMDiffAt G side anchor q hq).mdifferentiableAt (by simp)
  have hp := (endParameter_contMDiffAt G side anchor q hq).mdifferentiableAt (by simp)
  have hi := ((contMDiff_subtype_val (I := 𝓡 3)
    (U := KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K := K) side))
    (n := ∞)) (endBoundary G side anchor q)).mdifferentiableAt (by simp)
  have he : (Subtype.val :
      KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) → UnitS3)
        ∘ endBoundary G side anchor = Prod.fst ∘ endParameter G side anchor := rfl
  have hd := mfderiv_comp q hi hb
  rw [he, mfderiv_comp q ((contMDiffAt_fst (n := ∞)).mdifferentiableAt (by simp)) hp,
    mfderiv_fst] at hd
  have hv := congrArg (fun L => L X) hd
  change (mfderiv (𝓡 4) Completion.ambientEndModel (endParameter G side anchor) q X).1 =
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → UnitS3) (endBoundary G side anchor q))
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) q X) at hv
  unfold ASDGeometry.endSpatialVector
  rw [← endBoundary_eq G side anchor q hq, hv]
  exact (boundaryInclusion_isInvertible (ASDGeometry.endKnot (K := K) side)
    (endBoundary G side anchor q)).inverse_apply_self _

#print axioms endParameter_mfderiv_endVector
#print axioms endBoundary_mfderiv_endSpatialVector

end KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
