import KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateGram
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The actual original end volume is the product of the SAME patched
cone measure and the unchanged Lebesgue end time on t > 1.  This is
derived from the original MetricVolumeCondition, the actual product
metric, and genuine coordinate Jacobians.  No end-volume or Fubini
identity is added as a hypothesis. -/
/-! E21 SOURCE ONLY. Port of an unadopted CP028 source candidate.
The original source and its failed/unexecuted status remain preserved.
No theorem in this new module is qualified until exact source and fresh
all-owned native audits pass. Actual metric, charts, measures, time and
physical end map remain the original objects. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory Topology
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open NativeProductEndCoordinateSplit ActualProductEndCoordinateChart ActualProductEndCoordinateGram
open NativeProductEndSmoothOneForm NativeRiemannianParameterGram NativeRiemannianPartialChartMeasure

/-- Lebesgue measure on the original positive-time carrier, restricted
to the actual t > 1 region where the original product metric holds. -/
def nativeEndTailTimeMeasure : Measure Completion.PositiveTime :=
  Measure.comap (Subtype.val : Completion.PositiveTime → ℝ)
    ((volume : Measure ℝ).restrict (Ioi 1))

theorem nativeEndTailTimeMeasure_map :
    Measure.map (Subtype.val : Completion.PositiveTime → ℝ) nativeEndTailTimeMeasure =
      (volume : Measure ℝ).restrict (Ioi 1) := by
  have hE : MeasurableEmbedding (Subtype.val : Completion.PositiveTime → ℝ) :=
    Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have he : Measure.map (Subtype.val : Completion.PositiveTime → ℝ) nativeEndTailTimeMeasure =
      ((volume : Measure ℝ).restrict (Ioi 1)).restrict
        (range (Subtype.val : Completion.PositiveTime → ℝ)) :=
    hE.map_comap ((volume : Measure ℝ).restrict (Ioi 1))
  rw [he,Subtype.range_coe,
    Measure.restrict_restrict Completion.positiveTimeOpen.isOpen.measurableSet]
  congr 1
  apply inter_eq_right.mpr
  intro t ht
  change (0 : ℝ) < t
  exact lt_trans zero_lt_one ht

instance nativeEndTailTimeMeasure_sigmaFinite : SigmaFinite nativeEndTailTimeMeasure := by
  apply SigmaFinite.of_map nativeEndTailTimeMeasure
    (measurable_subtype_coe (p := fun t : ℝ => t ∈ Completion.positiveTimeOpen)).aemeasurable
  rw [nativeEndTailTimeMeasure_map]
  infer_instance

def nativeProductEndTail (K : Representative) (side : Bool) : Set (NativeEndProduct K side) :=
  {p | 1 < p.2.val}

theorem nativeProductEndTail_measurable (K : Representative) (side : Bool) :
    MeasurableSet (nativeProductEndTail K side) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd) |>.measurableSet

def nativeProductEndTailMeasure (K : Representative) (nu : ℝ) (side : Bool) :
    Measure (NativeEndProduct K side) :=
  (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) nu).prod nativeEndTailTimeMeasure

instance nativeProductEndTailMeasure_sigmaFinite (K : Representative) (nu : ℝ) (side : Bool) :
    SigmaFinite (nativeProductEndTailMeasure K nu side) := by
  unfold nativeProductEndTailMeasure
  infer_instance

def nativeEndTailCoordinateSet : Set (Model 4) := {z | 1 < (nativeEndCoordinateSplit z).2}

theorem nativeEndTailCoordinateSet_measurable : MeasurableSet nativeEndTailCoordinateSet :=
  isOpen_lt continuous_const (continuous_snd.comp nativeEndCoordinateSplit.continuous)
    |>.measurableSet

def nativeEndCoordinateDensity (K : Representative) (nu : ℝ) (z₀ : Circle) (side : Bool)
    (z : Model 4) : ℝ≥0∞ :=
  patchedConeCoordinateVolumeDensity (ASDGeometry.endKnot (K := K) side) nu z₀
    (nativeEndCoordinateSplit z).1

theorem nativeEndCoordinateDensity_measurable (K : Representative) (nu : ℝ)
    (z₀ : Circle) (side : Bool) : Measurable (nativeEndCoordinateDensity K nu z₀ side) :=
  (patchedConeCoordinateVolumeDensity_measurable _ _ _).comp
    (measurable_fst.comp nativeEndCoordinateSplit.continuous.measurable)

def nativeEndTailCoordinateMeasure (K : Representative) (nu : ℝ) (z₀ : Circle) (side : Bool) :
    Measure (Model 4) :=
  (volume.withDensity (nativeEndCoordinateDensity K nu z₀ side)).restrict nativeEndTailCoordinateSet

private theorem measurePreserving_withDensity_comp
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {mu : Measure X} {eta : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f mu eta) (w : Y → ℝ≥0∞) (hw : Measurable w) :
    MeasurePreserving f (mu.withDensity (w ∘ f)) (eta.withDensity w) := by
  refine ⟨hf.measurable,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf.measurable hs,withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs]
  exact hf.setLIntegral_comp_preimage hs hw

theorem nativeEndTailCoordinateMeasure_split (K : Representative) (nu : ℝ)
    (z₀ : Circle) (side : Bool) :
    Measure.map nativeEndCoordinateSplit (nativeEndTailCoordinateMeasure K nu z₀ side) =
      ((volume : Measure R3).withDensity
        (patchedConeCoordinateVolumeDensity (ASDGeometry.endKnot (K := K) side) nu z₀)).prod
          ((volume : Measure ℝ).restrict (Ioi 1)) := by
  let w : R3 → ℝ≥0∞ :=
    patchedConeCoordinateVolumeDensity (ASDGeometry.endKnot (K := K) side) nu z₀
  have hw : Measurable w := patchedConeCoordinateVolumeDensity_measurable _ _ _
  have h := measurePreserving_withDensity_comp nativeEndCoordinateSplit_measurePreserving
    (fun z : R3 × ℝ => w z.1) (hw.comp measurable_fst)
  have hset : MeasurableSet (univ ×ˢ Ioi (1 : ℝ) : Set (R3 × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have ht := h.restrict_preimage hset
  have he : nativeEndCoordinateSplit ⁻¹' (univ ×ˢ Ioi (1 : ℝ)) =
      nativeEndTailCoordinateSet := by ext z; simp [nativeEndTailCoordinateSet]
  rw [he] at ht
  have hprod : ((volume : Measure (R3 × ℝ)).withDensity (fun z => w z.1)).restrict
      (univ ×ˢ Ioi (1 : ℝ)) =
      ((volume : Measure R3).withDensity w).prod ((volume : Measure ℝ).restrict (Ioi 1)) := by
    change (((volume : Measure R3).prod (volume : Measure ℝ)).withDensity
      (fun z => w z.1)).restrict (univ ×ˢ Ioi (1 : ℝ)) = _
    rw [← prod_withDensity_left hw,← Measure.prod_restrict,Measure.restrict_univ]
  rw [hprod] at ht
  exact ht.map_eq

/-- The original patched-cone product measure has exactly the actual
four-dimensional Gram density in the retained global end coordinates. -/
theorem nativeProductEndTailMeasure_coordinates (K : Representative) (nu : ℝ)
    (z₀ : Circle) (side : Bool) :
    Measure.map (nativeProductEndCoordinates K z₀ side) (nativeProductEndTailMeasure K nu side) =
      nativeEndTailCoordinateMeasure K nu z₀ side := by
  have hc : MeasurePreserving (complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀)
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) nu)
      ((volume : Measure R3).withDensity
        (patchedConeCoordinateVolumeDensity (ASDGeometry.endKnot (K := K) side) nu z₀)) :=
    ⟨(complementCoordinates_contMDiff _ _).continuous.measurable,
      patchedConeMeasure_map_coordinates _ _ _⟩
  have ht : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  have hp := hc.prod ht
  apply nativeEndCoordinateSplit.toHomeomorph.measurableEmbedding.map_injective
  change Measure.map nativeEndCoordinateSplit
    (Measure.map (nativeProductEndCoordinates K z₀ side) (nativeProductEndTailMeasure K nu side)) =
      Measure.map nativeEndCoordinateSplit (nativeEndTailCoordinateMeasure K nu z₀ side)
  rw [Measure.map_map nativeEndCoordinateSplit.continuous.measurable
    (nativeProductEndCoordinates_contMDiff K z₀ side).continuous.measurable,
    nativeEndTailCoordinateMeasure_split]
  have he : nativeEndCoordinateSplit ∘ nativeProductEndCoordinates K z₀ side =
      Prod.map (complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀)
        (Subtype.val : Completion.PositiveTime → ℝ) := by
    funext p
    exact nativeEndCoordinateSplit.apply_symm_apply _
  rw [he]
  exact hp.map_eq

theorem nativeProductEndTailMeasure_restrict (K : Representative) (nu : ℝ) (side : Bool)
    (z₀ : Circle) :
    (nativeProductEndTailMeasure K nu side).restrict (nativeProductEndTail K side) =
      nativeProductEndTailMeasure K nu side := by
  have hC := (nativeProductEndCoordinates_isOpenEmbedding K z₀ side).measurableEmbedding
  have he : (nativeProductEndCoordinates K z₀ side) ⁻¹' nativeEndTailCoordinateSet =
      nativeProductEndTail K side := by
    ext p
    simp [nativeEndTailCoordinateSet,nativeProductEndTail,nativeProductEndCoordinates]
  apply hC.map_injective
  rw [← he,← hC.restrict_map,nativeProductEndTailMeasure_coordinates]
  exact Measure.restrict_restrict_of_subset (Set.Subset.refl _)

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem nativeEndCoordinateDensity_coordinates (nu : ℕ) (z₀ : Circle) (side : Bool)
    (p : NativeEndProduct K side) :
    nativeEndCoordinateDensity K (nu : ℝ) z₀ side (nativeProductEndCoordinates K z₀ side p) =
      ENNReal.ofReal (Real.sqrt
        (patchedConeCoordinateGram (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ p.1).det) := by
  simp only [nativeEndCoordinateDensity,nativeProductEndCoordinates,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [patchedConeCoordinateVolumeDensity,dite_eq_left (complementCoordinates_mem _ _ p.1)]
  have he : (⟨complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ p.1,
      complementCoordinates_mem _ _ p.1⟩ : complementCoordinateOpen
        (ASDGeometry.endKnot (K := K) side) z₀) =
      complementCoordinateDiffeomorph (ASDGeometry.endKnot (K := K) side) z₀ p.1 := rfl
  rw [he,Diffeomorph.symm_apply_apply]

/-- Every measurable piece of the genuine tail has exactly the actual
product volume, even when it meets many preferred original charts. -/
theorem nativeProductEndPoint_measure_image
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (mu : ASDGeometry.VolumeMeasure G) (hmu : ASDGeometry.MetricVolumeCondition G D.metric mu)
    (z₀ : Circle) (side : Bool) (A : Set (NativeEndProduct K side)) (hA : MeasurableSet A)
    (hAt : A ⊆ nativeProductEndTail K side) :
    mu (nativeProductEndPoint G side '' A) = nativeProductEndTailMeasure K (nu : ℝ) side A := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let C := nativeProductEndCoordinates K z₀ side
  let e := nativeProductEndPhysicalChart G z₀ side
  have hC := (nativeProductEndCoordinates_isOpenEmbedding K z₀ side).measurableEmbedding
  have hCA : MeasurableSet (C '' A) := hC.measurableSet_image.mpr hA
  have hsub : C '' A ⊆ e.source := by
    rintro z ⟨p,hp,rfl⟩
    rw [nativeProductEndPhysicalChart_source]
    exact ⟨p,rfl⟩
  have him : e '' (C '' A) = nativeProductEndPoint G side '' A := by
    rw [← image_comp]
    apply Set.image_congr
    intro p hp
    exact nativeProductEndPhysicalChart_coordinates G z₀ side p
  have htail : C '' A ⊆ nativeEndTailCoordinateSet := by
    rintro z ⟨p,hp,rfl⟩
    change 1 < (nativeEndCoordinateSplit (nativeProductEndCoordinates K z₀ side p)).2
    simpa only [nativeProductEndCoordinates,ContinuousLinearEquiv.apply_symm_apply] using
      (show 1 < p.2.val from hAt hp)
  calc
    mu (nativeProductEndPoint G side '' A) = ∫⁻ z in C '' A,
        ENNReal.ofReal (Real.sqrt (actualParameterGram G D.metric e z).det) := by
      rw [← him]
      exact actualPartialChart_measure_image G D.metric mu hmu e
        (nativeProductEndPhysicalChart_contMDiffOn G z₀ side) (C '' A) hCA hsub
    _ = ∫⁻ z in C '' A, nativeEndCoordinateDensity K (nu : ℝ) z₀ side z := by
      apply setLIntegral_congr_fun hCA
      rintro z ⟨p,hp,rfl⟩
      change ENNReal.ofReal (Real.sqrt (actualParameterGram G D.metric
          (nativeProductEndPhysicalChart G z₀ side)
          (nativeProductEndCoordinates K z₀ side p)).det) =
        nativeEndCoordinateDensity K (nu : ℝ) z₀ side (nativeProductEndCoordinates K z₀ side p)
      rw [nativeProductEndPhysicalChart_gram_det G nu D hD z₀ side p (hAt hp),
        nativeEndCoordinateDensity_coordinates]
    _ = nativeEndTailCoordinateMeasure K (nu : ℝ) z₀ side (C '' A) := by
      rw [nativeEndTailCoordinateMeasure,Measure.restrict_apply hCA,
        inter_eq_left.mpr htail,withDensity_apply _ hCA]
    _ = nativeProductEndTailMeasure K (nu : ℝ) side A := by
      rw [← nativeProductEndTailMeasure_coordinates K (nu : ℝ) z₀ side,
        Measure.map_apply hC.measurable hCA,preimage_image_eq _ hC.injective]

/-- This is the actual end-volume supplier for Fubini and original L2
slice arguments. Its target is the SAME original physical tail and mu. -/
theorem nativeProductEndPoint_tail_measurePreserving
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (mu : ASDGeometry.VolumeMeasure G) (hmu : ASDGeometry.MetricVolumeCondition G D.metric mu)
    (z₀ : Circle) (side : Bool) :
    MeasurePreserving (nativeProductEndPoint G side)
      (nativeProductEndTailMeasure K (nu : ℝ) side)
      (mu.restrict (nativeProductEndPoint G side '' nativeProductEndTail K side)) := by
  have hP := (nativeProductEndPoint_isOpenEmbedding G side).measurableEmbedding
  refine ⟨hP.measurable,?_⟩
  apply Measure.ext
  intro V hV
  have hpre := hP.measurable hV
  have hT := nativeProductEndTail_measurable K side
  have hA : MeasurableSet (nativeProductEndTail K side ∩ nativeProductEndPoint G side ⁻¹' V) :=
    hT.inter hpre
  calc
    Measure.map (nativeProductEndPoint G side) (nativeProductEndTailMeasure K (nu : ℝ) side) V =
        nativeProductEndTailMeasure K (nu : ℝ) side (nativeProductEndPoint G side ⁻¹' V) :=
      Measure.map_apply hP.measurable hV
    _ = nativeProductEndTailMeasure K (nu : ℝ) side
        (nativeProductEndTail K side ∩ nativeProductEndPoint G side ⁻¹' V) := by
      have h := congrArg (fun eta : Measure (NativeEndProduct K side) =>
        eta (nativeProductEndPoint G side ⁻¹' V))
          (nativeProductEndTailMeasure_restrict K (nu : ℝ) side z₀)
      rw [Measure.restrict_apply hpre,inter_comm] at h
      exact h.symm
    _ = mu (nativeProductEndPoint G side ''
        (nativeProductEndTail K side ∩ nativeProductEndPoint G side ⁻¹' V)) :=
      (nativeProductEndPoint_measure_image G nu D hD mu hmu z₀ side _ hA inter_subset_left).symm
    _ = mu (V ∩ nativeProductEndPoint G side '' nativeProductEndTail K side) := by
      rw [image_inter_preimage,inter_comm]
    _ = (mu.restrict (nativeProductEndPoint G side '' nativeProductEndTail K side)) V :=
      (Measure.restrict_apply hV).symm

#print axioms nativeProductEndTailMeasure_coordinates
#print axioms nativeProductEndPoint_measure_image
#print axioms nativeProductEndPoint_tail_measurePreserving

end KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
