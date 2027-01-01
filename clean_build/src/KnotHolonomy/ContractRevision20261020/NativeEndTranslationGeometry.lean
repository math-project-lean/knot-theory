import KnotHolonomy.ContractRevision20261020.NativeEndTranslation

/-!
The translation acts on the original physical end, as an actual smooth
open embedding. Its derivative is identified through the same original
open-complement inclusion inverse, before the product metric is used.
-/
noncomputable section
open Set Function Bundle Manifold Filter Topology
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeEndTranslationGeometry
open KnotHolonomy.FullContracts20261013
open NativeEndTranslation NativeEndParameterGeometry NativeEndReferenceCalculus
open PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem nativePositiveTimeShift_isOpenEmbedding (c : ℝ) (hc : 0 ≤ c) :
    IsOpenEmbedding (nativePositiveTimeShift c hc) := by
  apply IsOpenEmbedding.of_comp (nativePositiveTimeShift c hc)
    Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal
  change IsOpenEmbedding ((Homeomorph.addRight c) ∘
    (Subtype.val : Completion.PositiveTime → ℝ))
  exact (Homeomorph.addRight c).isOpenEmbedding.comp
    Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal

theorem nativeEndShift_isOpenEmbedding (c : ℝ) (hc : 0 ≤ c) :
    IsOpenEmbedding (nativeEndShift c hc) := by
  change IsOpenEmbedding (Prod.map (id : UnitS3 → UnitS3) (nativePositiveTimeShift c hc))
  exact IsOpenEmbedding.id.prodMap (nativePositiveTimeShift_isOpenEmbedding c hc)

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem nativeEndSourcePoint_isOpenEmbedding (side : Bool) :
    IsOpenEmbedding (endSourcePoint (G := G) side) := by
  apply IsOpenEmbedding.of_comp (endSourcePoint (G := G) side)
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  change IsOpenEmbedding (ASDGeometry.openEndMap (d := d) side ∘
    (Subtype.val : endSource (G := G) side → UnitS3 × Completion.PositiveTime))
  exact (actualOpenEnd_isOpenEmbedding G side).comp
    (endSource (G := G) side).isOpen.isOpenEmbedding_subtypeVal

/-- Actual end map at the translated physical point, not a replacement
ambient manifold or a reparametrized cone model. -/
def nativeEndPhysicalMap (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (p : endSource (G := G) side) : ASDGeometry.Complement G :=
  ASDGeometry.endPoint G side (nativeEndShift c hc p.val)
    ((nativeEndShift_offAxis_iff G side c hc p.val).mpr p.property)

theorem nativeEndPhysicalMap_contMDiff (side : Bool) (c : ℝ) (hc : 0 ≤ c) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (nativeEndPhysicalMap G side c hc) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen (nativeEndPhysicalMap G side c hc)).mp
  exact (actualOpenEnd_isImmersion G side).contMDiff.comp
    ((nativeEndShift_contMDiff c hc).comp contMDiff_subtype_val)

theorem nativeEndPhysicalMap_isOpenEmbedding (side : Bool) (c : ℝ) (hc : 0 ≤ c) :
    IsOpenEmbedding (nativeEndPhysicalMap G side c hc) := by
  apply IsOpenEmbedding.of_comp (nativeEndPhysicalMap G side c hc)
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  change IsOpenEmbedding (ASDGeometry.openEndMap (d := d) side ∘
    (nativeEndShift c hc ∘ (Subtype.val : endSource (G := G) side →
      UnitS3 × Completion.PositiveTime)))
  exact (actualOpenEnd_isOpenEmbedding G side).comp
    ((nativeEndShift_isOpenEmbedding c hc).comp
      (endSource (G := G) side).isOpen.isOpenEmbedding_subtypeVal)

/-- The original physical end inclusion has the original endVector as
differential, with the actual open-source differential retained. -/
theorem nativeEndSourcePoint_mfderiv (side : Bool) (p : endSource (G := G) side)
    (v : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mfderiv Completion.ambientEndModel (𝓡 4) (endSourcePoint (G := G) side) p v =
      ASDGeometry.endVector G side p.val p.property
        (mfderiv Completion.ambientEndModel Completion.ambientEndModel
          (Subtype.val : endSource (G := G) side → UnitS3 × Completion.PositiveTime) p v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := endSourcePoint (G := G) side
  let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  let par : endSource (G := G) side → UnitS3 × Completion.PositiveTime := Subtype.val
  have hf := ((endSourcePoint_contMDiff (G := G) side) p).mdifferentiableAt (by simp)
  have hi := ((actualComplement_inclusion_contMDiff G) (f p)).mdifferentiableAt (by simp)
  have hp := ((contMDiff_subtype_val (I := Completion.ambientEndModel)
    (U := endSource (G := G) side) (n := ∞)) p).mdifferentiableAt (by simp)
  have ho := ((actualOpenEnd_isImmersion G side).contMDiff p.val).mdifferentiableAt (by simp)
  have hd : mfderiv Completion.ambientEndModel (𝓡 4) (inc ∘ f) p =
      mfderiv Completion.ambientEndModel (𝓡 4)
        (ASDGeometry.openEndMap (d := d) side ∘ par) p := rfl
  rw [mfderiv_comp p hi hf, mfderiv_comp p ho hp] at hd
  have hv := congrArg (fun L => L v) hd
  change mfderiv (𝓡 4) (𝓡 4) inc (f p)
      (mfderiv Completion.ambientEndModel (𝓡 4) f p v) =
    mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side) p.val
      (mfderiv Completion.ambientEndModel Completion.ambientEndModel par p v) at hv
  change mfderiv Completion.ambientEndModel (𝓡 4) f p v =
    (mfderiv (𝓡 4) (𝓡 4) inc (f p)).inverse
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side) p.val
        (mfderiv Completion.ambientEndModel Completion.ambientEndModel par p v))
  exact ((actualComplement_inclusion_isInvertible G (f p)).inverse_apply_self _).symm.trans
    (congrArg (mfderiv (𝓡 4) (𝓡 4) inc (f p)).inverse hv)

/-- The SAME translated physical map differentiates to the actual
translated endVector, without replacing the source tangent space. -/
theorem nativeEndPhysicalMap_mfderiv (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (p : endSource (G := G) side) (v : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mfderiv Completion.ambientEndModel (𝓡 4) (nativeEndPhysicalMap G side c hc) p v =
      ASDGeometry.endVector G side (nativeEndShift c hc p.val)
        ((nativeEndShift_offAxis_iff G side c hc p.val).mpr p.property)
        (mfderiv Completion.ambientEndModel Completion.ambientEndModel
          (nativeEndShift c hc) p.val
          (mfderiv Completion.ambientEndModel Completion.ambientEndModel
            (Subtype.val : endSource (G := G) side → UnitS3 × Completion.PositiveTime) p v)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := nativeEndPhysicalMap G side c hc
  let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  let par : endSource (G := G) side → UnitS3 × Completion.PositiveTime := Subtype.val
  have hf := ((nativeEndPhysicalMap_contMDiff G side c hc) p).mdifferentiableAt (by simp)
  have hi := ((actualComplement_inclusion_contMDiff G) (f p)).mdifferentiableAt (by simp)
  have hp := ((contMDiff_subtype_val (I := Completion.ambientEndModel)
    (U := endSource (G := G) side) (n := ∞)) p).mdifferentiableAt (by simp)
  have ht := ((nativeEndShift_contMDiff c hc) p.val).mdifferentiableAt (by simp)
  have ho := ((actualOpenEnd_isImmersion G side).contMDiff
    (nativeEndShift c hc p.val)).mdifferentiableAt (by simp)
  have hd : mfderiv Completion.ambientEndModel (𝓡 4) (inc ∘ f) p =
      mfderiv Completion.ambientEndModel (𝓡 4)
        (ASDGeometry.openEndMap (d := d) side ∘ (nativeEndShift c hc ∘ par)) p := rfl
  rw [mfderiv_comp p hi hf, mfderiv_comp p ho (ht.comp p hp),
    mfderiv_comp p ht hp] at hd
  have hv := congrArg (fun L => L v) hd
  change mfderiv (𝓡 4) (𝓡 4) inc (f p)
      (mfderiv Completion.ambientEndModel (𝓡 4) f p v) =
    mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side)
      (nativeEndShift c hc p.val)
      (mfderiv Completion.ambientEndModel Completion.ambientEndModel (nativeEndShift c hc) p.val
        (mfderiv Completion.ambientEndModel Completion.ambientEndModel par p v)) at hv
  change mfderiv Completion.ambientEndModel (𝓡 4) f p v =
    (mfderiv (𝓡 4) (𝓡 4) inc (f p)).inverse
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side)
        (nativeEndShift c hc p.val)
        (mfderiv Completion.ambientEndModel Completion.ambientEndModel (nativeEndShift c hc) p.val
          (mfderiv Completion.ambientEndModel Completion.ambientEndModel par p v)) )
  exact ((actualComplement_inclusion_isInvertible G (f p)).inverse_apply_self _).symm.trans
    (congrArg (mfderiv (𝓡 4) (𝓡 4) inc (f p)).inverse hv)

/-- Genuine physical pullback metric identity. Both sides are derivatives
of the actual maps on the same original open-end source. -/
theorem nativeEndPhysicalMap_metric (nu : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G nu D) (side : Bool) (c : ℝ) (hc : 0 ≤ c)
    (p : endSource (G := G) side) (ht : 1 < p.val.2.val)
    (u v : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    D.metric.tensor (nativeEndPhysicalMap G side c hc p)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeEndPhysicalMap G side c hc) p u)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeEndPhysicalMap G side c hc) p v) =
    D.metric.tensor (endSourcePoint (G := G) side p)
      (mfderiv Completion.ambientEndModel (𝓡 4) (endSourcePoint (G := G) side) p u)
      (mfderiv Completion.ambientEndModel (𝓡 4) (endSourcePoint (G := G) side) p v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [nativeEndPhysicalMap_mfderiv, nativeEndPhysicalMap_mfderiv,
    nativeEndSourcePoint_mfderiv, nativeEndSourcePoint_mfderiv]
  exact nativeEndShift_metric G nu D hD side c hc p.val ht p.property _ _

end KnotHolonomy.ContractRevision20261020.NativeEndTranslationGeometry
