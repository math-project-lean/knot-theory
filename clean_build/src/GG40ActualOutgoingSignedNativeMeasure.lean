import GG40ActualOutgoingFinalP015Measure
import GG40ActualOutgoingSameNativeSeam
import GG40ActualOutgoingRetainedCoreMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Topology MeasureTheory Metric
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceOpenCollarGluing SourceCapMetricBoundaryCoverage
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (hn : 0 < n) (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local notation "Y" => originalFullBoundary x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Tail" => OriginalOutgoingNativeClosedTail x d n
local notation "RawWindow" => OutgoingBoundary x d n × outgoingSmallTime B.gamma
local notation "R" => rightInclusion (outgoingActualNativeOverlap x d n hn)
local notation "Ccore" => actualOutgoingNativeClosedCoreMap x d n hn
local notation "Eout" => actualOutgoingNativeClosedTailMap x d n hn
local notation "zeroSeam" => actualOutgoingNativeBoundaryZero x d n hn
local notation "Fcap" => actualGG40P015WindowCap x d n B.gamma B.gamma_lt_width.le
local notation "Rminus" => actualGG40NegativeWindowPoint x d n B.gamma B.gamma_lt_width.le hn
local notation "lambdaB" => sameOutgoingBoundaryMeasure x d n S hn anchor B
local notation "rawProduct" => Measure.prod (sameOutgoingBoundaryMeasure x d n S hn anchor B) (outgoingAcceptedRawTimeMeasure B.gamma)

local instance : MeasurableSpace Y := borel _
local instance : BorelSpace Y := ⟨rfl⟩
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

private def fullRealTail (q : Tail) : Y × ℝ := (q.1,q.2.val)

private theorem fullRealTail_embed :
    MeasurableEmbedding (fullRealTail x d n) :=
  MeasurableEmbedding.prodMap
    (hg := (MeasurableEmbedding.id : MeasurableEmbedding (id : Y → Y)))
    (hf := MeasurableEmbedding.subtype_coe (isClosed_Ici.measurableSet :
      MeasurableSet (Ici (0:ℝ))))

/-- Restrict ambient real cylinder before reading back on the actual half-line. -/
def actualGG40TailNativeMeasure : Measure Tail :=
  Measure.comap (fullRealTail x d n) ((lambdaB).prod (volume : Measure ℝ))

/-- Outgoing compact core and end use the exact same selected original B.
The degree normalization belongs to the later physical pushforward, not here. -/
def actualGG40NativeSeamMeasure : Measure N :=
  Measure.map Ccore B.sigma + Measure.map Eout (actualGG40TailNativeMeasure x d n hn S anchor B)

private def positiveTailParameter (q : RawWindow) : Tail :=
  (q.1,⟨q.2.val,q.2.property.1.le⟩)

private theorem positiveTailParameter_measurable :
    Measurable (positiveTailParameter x d n hn S anchor B) :=
  measurable_fst.prodMk
    ((measurable_subtype_coe.comp measurable_snd).subtype_mk)

/-- The actual right-chart point with the original positive outward clock. -/
def actualGG40PositiveWindowPoint (q : RawWindow) : N :=
  Eout (positiveTailParameter x d n hn S anchor B q)

private theorem measurable_core : Measurable Ccore :=
  (actualOutgoingNativeClosedCoreMap_isClosedEmbedding x d n hn).isEmbedding.continuous.measurable

private theorem measurable_tail : Measurable Eout :=
  (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isEmbedding.continuous.measurable

private theorem negativeRange_measurable : MeasurableSet (range Rminus) := by
  rw [actualGG40NegativeWindow_range x d n B.gamma B.gamma_lt_width.le hn]
  exact ((rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).isOpenMap _
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))).measurableSet

private theorem positiveRange_eq :
    range (actualGG40PositiveWindowPoint x d n hn S anchor B) =
      R '' {q : OriginalOutgoingNativeTail x d n | q.2.val ∈ Ioo (0:ℝ) B.gamma} := by
  ext a
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨outgoingClosedTailInclusion x d n (positiveTailParameter x d n hn S anchor B q),
      q.2.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(q.1,⟨q.2.val,hq⟩),?_⟩
    apply congrArg R
    exact Prod.ext rfl (Subtype.ext rfl)

private theorem positiveRange_measurable :
    MeasurableSet (range (actualGG40PositiveWindowPoint x d n hn S anchor B)) := by
  rw [positiveRange_eq]
  exact ((rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).isOpenMap _
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))).measurableSet

private theorem positive_preimage_core :
    Ccore ⁻¹' range (actualGG40PositiveWindowPoint x d n hn S anchor B) = ∅ := by
  ext a
  constructor
  · rintro ⟨q,hq⟩
    have ha : Ccore a ∈ range Ccore ∩ range Eout :=
      ⟨⟨a,rfl⟩,⟨positiveTailParameter x d n hn S anchor B q,hq⟩⟩
    rw [actualOutgoingNativeCore_closedTail_inter] at ha
    obtain ⟨y,hy⟩ := ha
    have h : R (y,outgoingNativeZeroClock x d) =
        R (outgoingClosedTailInclusion x d n (positiveTailParameter x d n hn S anchor B q)) :=
      hy.trans hq.symm
    have hclock := congrArg (fun z : OriginalOutgoingNativeTail x d n => z.2.val)
      ((rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective h)
    change (0:ℝ) = q.2.val at hclock
    exact False.elim (q.2.property.1.ne hclock)
  · intro h
    exact False.elim h

private theorem positive_preimage_tail :
    Eout ⁻¹' range (actualGG40PositiveWindowPoint x d n hn S anchor B) =
      range (positiveTailParameter x d n hn S anchor B) := by
  ext t
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q,(actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).injective hq⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q,rfl⟩

private theorem map_comap_through {A D T : Type*}
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace T]
    (i : D → T) (j : A → D) (μ : Measure T)
    (hi : MeasurableEmbedding i) (hj : Measurable j)
    (hij : MeasurableEmbedding (i ∘ j)) :
    Measure.map j (Measure.comap (i ∘ j) μ) =
      (Measure.comap i μ).restrict (range j) := by
  ext s hs
  rw [Measure.map_apply hj hs,hij.comap_apply,Measure.restrict_apply hs,hi.comap_apply]
  congr 1
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨j q,⟨hq,⟨q,rfl⟩⟩,rfl⟩
  · rintro ⟨v,⟨hv,⟨q,rfl⟩⟩,rfl⟩
    exact ⟨q,hv,rfl⟩

private theorem acceptedProductPositiveTail :
    Measure.map (positiveTailParameter x d n hn S anchor B) (rawProduct) =
      (actualGG40TailNativeMeasure x d n hn S anchor B).restrict
        (range (positiveTailParameter x d n hn S anchor B)) := by
  let i := fullRealTail x d n
  let j := positiveTailParameter x d n hn S anchor B
  have hij : MeasurableEmbedding (i ∘ j) :=
    MeasurableEmbedding.prodMap
      (hg := (MeasurableEmbedding.id : MeasurableEmbedding (id : Y → Y)))
      (hf := outgoingAcceptedTime_measurableEmbedding B.gamma)
  have hr : range (i ∘ j) = (univ : Set Y) ×ˢ Ioo (0:ℝ) B.gamma := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨mem_univ _,q.2.property⟩
    · intro hp
      exact ⟨(p.1,⟨p.2,hp.2⟩),rfl⟩
  have hraw : rawProduct = Measure.comap (i ∘ j) ((lambdaB).prod (volume : Measure ℝ)) := by
    apply hij.map_injective
    rw [hij.map_comap,hr]
    exact sameOutgoingBoundaryProduct_fullCylinder_restriction x d n S hn anchor B
  rw [hraw]
  exact map_comap_through i j _ (fullRealTail_embed x d n)
    (positiveTailParameter_measurable x d n hn S anchor B) hij

/-- The exact outward half consumes only the same original raw-time product. -/
theorem actualGG40NativeSeamMeasure_positive :
    (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict
      (range (actualGG40PositiveWindowPoint x d n hn S anchor B)) =
      Measure.map (actualGG40PositiveWindowPoint x d n hn S anchor B) (rawProduct) := by
  have h := positiveRange_measurable x d n hn S anchor B
  rw [actualGG40NativeSeamMeasure,Measure.restrict_add,
    Measure.restrict_map (measurable_core x d n hn) h,
    Measure.restrict_map (measurable_tail x d n hn) h,
    positive_preimage_core,positive_preimage_tail,Measure.restrict_empty,Measure.map_zero,zero_add,
    ← acceptedProductPositiveTail x d n hn S anchor B,
    Measure.map_map (measurable_tail x d n hn) (positiveTailParameter_measurable x d n hn S anchor B)] <;> rfl

/-- The inward half consumes the actual CP004B cap point and the exact same
P015 σ identity, not a generic overlap-measure hypothesis. -/
theorem actualGG40NativeSeamMeasure_negative (hS : S.GeometryConditions) :
    (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict (range Rminus) =
      Measure.map Rminus (rawProduct) := by
  have h := negativeRange_measurable x d n hn S anchor B
  have hF : Measurable Fcap := by
    have hEq := funext (actualGG40P015Accepted_eq_cp004b x d n B.gamma B.gamma_lt_width.le hn)
    rw [← hEq]
    exact (Geometry.GG41OutgoingPhysicalMeasure.outgoingAcceptedProductCap_isOpenEmbedding x d n hn B.gamma
      B.gamma_lt_width.le).measurableEmbedding.measurable
  rw [actualGG40NativeSeamMeasure,Measure.restrict_add,
    Measure.restrict_map (measurable_core x d n hn) h,
    Measure.restrict_map (measurable_tail x d n hn) h,
    actualGG40NegativeWindow_core_preimage,actualGG40NegativeWindow_tail_preimage,
    Measure.restrict_empty,Measure.map_zero,add_zero]
  change Measure.map Ccore (B.sigma.restrict (range Fcap)) = _
  rw [← actualGG40P015WindowCap_measure x d n S hn anchor B hS,
    Measure.map_map (measurable_core x d n hn) hF]
  congr 1
  funext q
  exact actualGG40ClosedCore_on_negative_window x d n B.gamma B.gamma_lt_width.le hn q

private theorem zero_preimage_core :
    Ccore ⁻¹' range zeroSeam = capProjectedBoundary x d n := by
  ext a
  constructor
  · rintro ⟨y,hy⟩
    have hya : y.val.1 = a :=
      (actualOutgoingNativeClosedCoreMap_isClosedEmbedding x d n hn).injective
        ((actualOutgoingNativeBoundaryZero_closedCore x d n hn y).trans hy)
    change ‖(capBranchedProjection x d n a).val‖ = 1
    rw [← hya,show (capBranchedProjection x d n y.val.1).val = y.val.2.val from y.property]
    exact mem_sphere_zero_iff_norm.mp y.val.2.property
  · intro ha
    have hnrm : ‖(capBranchedProjection x d n a).val‖ = 1 := ha
    have hnot : a ∉ nativeAuxCapInterior x d n := by
      intro h
      exact (mem_ball_zero_iff.mp h).ne hnrm
    let y := originalActualNativeBoundaryPoint x d n a hnot
    exact ⟨y,(actualOutgoingNativeBoundaryZero_closedCore x d n hn y).symm⟩

private theorem zero_preimage_tail :
    Eout ⁻¹' range zeroSeam = {q : Tail | q.2.val = 0} := by
  ext q
  constructor
  · rintro ⟨y,hy⟩
    change R (y,outgoingNativeZeroClock x d) = R (outgoingClosedTailInclusion x d n q) at hy
    have hclock := congrArg (fun z : OriginalOutgoingNativeTail x d n => z.2.val)
      ((rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective hy)
    exact hclock.symm
  · intro h
    refine ⟨q.1,?_⟩
    apply congrArg R
    exact Prod.ext rfl (Subtype.ext h.symm)

/-- The actual codimension-one seam has no residual mass in either summand. -/
theorem actualGG40NativeSeamMeasure_zero :
    actualGG40NativeSeamMeasure x d n hn S anchor B (range zeroSeam) = 0 := by
  letI : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
  have hmeas : MeasurableSet (range zeroSeam) :=
    (actualOutgoingNativeBoundaryZero_compact x d n hn).isClosed.measurableSet
  have hcore : B.sigma (capProjectedBoundary x d n) = 0 :=
    actualOutgoingRetainedCoreNativeMeasure_boundary_null x d n hn S anchor
      B.g B.sigma B.nu B.W B.V B.physical
  have htail : actualGG40TailNativeMeasure x d n hn S anchor B {q : Tail | q.2.val = 0} = 0 := by
    rw [actualGG40TailNativeMeasure,(fullRealTail_embed x d n).comap_apply]
    apply measure_mono_null (t := (univ : Set Y) ×ˢ ({0} : Set ℝ))
    · rintro _ ⟨q,hq,rfl⟩
      exact ⟨mem_univ _,hq⟩
    · rw [Measure.prod_prod,Real.volume_singleton,mul_zero]
  rw [actualGG40NativeSeamMeasure,Measure.add_apply,Measure.map_apply (measurable_core x d n hn) hmeas,
    Measure.map_apply (measurable_tail x d n hn) hmeas,zero_preimage_core,zero_preimage_tail,hcore,htail,zero_add]

/-- Entire original signed R chart at the actual retained width; includes zero. -/
def actualGG40SignedCorridor : Set N :=
  R '' {q : OriginalOutgoingNativeTail x d n | q.2.val ∈ Ioo (-B.gamma) B.gamma}

private theorem zeroRange_eq :
    range zeroSeam = R '' {q : OriginalOutgoingNativeTail x d n | q.2.val = 0} := by
  ext a
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(y,outgoingNativeZeroClock x d),rfl,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨q.1,?_⟩
    apply congrArg R
    exact Prod.ext rfl (Subtype.ext hq.symm)

private theorem actualGG40SignedCorridor_partition :
    actualGG40SignedCorridor x d n hn S anchor B =
      (range Rminus ∪ range zeroSeam) ∪
        range (actualGG40PositiveWindowPoint x d n hn S anchor B) := by
  rw [actualGG40SignedCorridor,
    actualGG40NegativeWindow_range x d n B.gamma B.gamma_lt_width.le hn,
    zeroRange_eq,positiveRange_eq,← Set.image_union,← Set.image_union]
  congr 1
  ext q
  change (-B.gamma < q.2.val ∧ q.2.val < B.gamma) ↔
    ((-B.gamma < q.2.val ∧ q.2.val < 0) ∨ q.2.val = 0) ∨
      (0 < q.2.val ∧ q.2.val < B.gamma)
  constructor
  · rintro ⟨hL,hU⟩
    rcases lt_trichotomy q.2.val 0 with h | h | h
    · exact Or.inl (Or.inl ⟨hL,h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h,hU⟩
  · have hpos : 0 < B.gamma := B.gamma_pos
    rintro ((⟨hL,hN⟩ | hZ) | ⟨hP,hU⟩) <;> constructor <;> linarith

private theorem right_images_disjoint
    (A D : Set (OriginalOutgoingNativeTail x d n)) (hAD : Disjoint A D) :
    Disjoint (R '' A) (R '' D) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,h⟩
  have he := (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective h
  exact Set.disjoint_left.mp hAD hp (he ▸ hq)

/-- Exact assembled restriction on the actual signed window. The two raw
Lebesgue terms use the SAME B and same clock, and zero contributes no mass. -/
theorem actualGG40NativeSeamMeasure_signed (hS : S.GeometryConditions) :
    (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict
      (actualGG40SignedCorridor x d n hn S anchor B) =
    Measure.map Rminus (rawProduct) +
      Measure.map (actualGG40PositiveWindowPoint x d n hn S anchor B) (rawProduct) := by
  let U := {q : OriginalOutgoingNativeTail x d n | q.2.val ∈ Ioo (-B.gamma) 0}
  let Z := {q : OriginalOutgoingNativeTail x d n | q.2.val = 0}
  let V := {q : OriginalOutgoingNativeTail x d n | q.2.val ∈ Ioo (0:ℝ) B.gamma}
  have hU : range Rminus = R '' U :=
    actualGG40NegativeWindow_range x d n B.gamma B.gamma_lt_width.le hn
  have hZ : range zeroSeam = R '' Z := zeroRange_eq x d n hn
  have hV : range (actualGG40PositiveWindowPoint x d n hn S anchor B) = R '' V :=
    positiveRange_eq x d n hn S anchor B
  have hdis₁ : Disjoint (range Rminus) (range zeroSeam) := by
    rw [hU,hZ]
    apply right_images_disjoint x d n hn
    apply Set.disjoint_left.mpr
    intro q hu hz
    change q.2.val = 0 at hz
    exact (lt_irrefl (0:ℝ)) (hz ▸ hu.2)
  have hdis₂ : Disjoint (range Rminus ∪ range zeroSeam)
      (range (actualGG40PositiveWindowPoint x d n hn S anchor B)) := by
    rw [hU,hZ,hV,← Set.image_union]
    apply right_images_disjoint x d n hn
    apply Set.disjoint_left.mpr
    rintro q (hu | hz) hv
    · exact (not_lt_of_ge hv.1.le) hu.2
    · change q.2.val = 0 at hz
      exact (lt_irrefl (0:ℝ)) (hz ▸ hv.1)
  letI : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
  have hmZ : MeasurableSet (range zeroSeam) :=
    (actualOutgoingNativeBoundaryZero_compact x d n hn).isClosed.measurableSet
  have hmV := positiveRange_measurable x d n hn S anchor B
  have hzero :
      (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict (range zeroSeam) = 0 :=
    Measure.restrict_eq_zero.mpr (actualGG40NativeSeamMeasure_zero x d n hn S anchor B)
  rw [actualGG40SignedCorridor_partition,Measure.restrict_union hdis₂ hmV,
    Measure.restrict_union hdis₁ hmZ,hzero,add_zero,
    actualGG40NativeSeamMeasure_negative x d n hn S anchor B hS,
    actualGG40NativeSeamMeasure_positive x d n hn S anchor B]

local notation "SignedWindow" => Y × Ioo (-B.gamma) B.gamma

def signedWindowReal (q : SignedWindow) : Y × ℝ := (q.1,q.2.val)

private theorem signedWindowReal_embed :
    MeasurableEmbedding (signedWindowReal x d n hn S anchor B) :=
  MeasurableEmbedding.prodMap
    (hg := (MeasurableEmbedding.id : MeasurableEmbedding (id : Y → Y)))
    (hf := MeasurableEmbedding.subtype_coe isOpen_Ioo.measurableSet)

/-- Literal sign-preserving parameter on the complete signed interval. -/
def actualGG40SignedWindowParameter (q : SignedWindow) : N :=
  R (q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property.1⟩)

private def negativeAccepted (q : RawWindow) : SignedWindow :=
  (q.1,⟨-q.2.val,neg_lt_neg q.2.property.2,(neg_lt_zero.mpr q.2.property.1).trans B.gamma_pos⟩)

private def positiveAccepted (q : RawWindow) : SignedWindow :=
  (q.1,⟨q.2.val,(neg_lt_zero.mpr B.gamma_pos).trans q.2.property.1,q.2.property.2⟩)

private theorem negativeAccepted_measurable :
    Measurable (negativeAccepted x d n hn S anchor B) :=
  measurable_fst.prodMk (((measurable_subtype_coe.comp measurable_snd).neg).subtype_mk)

private theorem positiveAccepted_measurable :
    Measurable (positiveAccepted x d n hn S anchor B) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).subtype_mk)

private theorem signedWindowParameter_measurable :
    Measurable (actualGG40SignedWindowParameter x d n hn S anchor B) :=
  ((rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).measurable

private theorem exact_signed_time_product :
    Measure.map (negativeAccepted x d n hn S anchor B) (rawProduct) +
      Measure.map (positiveAccepted x d n hn S anchor B) (rawProduct) =
    Measure.comap (signedWindowReal x d n hn S anchor B) ((lambdaB).prod (volume : Measure ℝ)) := by
  let k := signedWindowReal x d n hn S anchor B
  let i : RawWindow → Y × ℝ := Prod.map id Subtype.val
  let j : Y × ℝ → Y × ℝ := Prod.map id Neg.neg
  let μ : Measure (Y × ℝ) := (lambdaB).prod (volume : Measure ℝ)
  let U : Set (Y × ℝ) := univ ×ˢ Ioo (-B.gamma) 0
  let Z : Set (Y × ℝ) := univ ×ˢ {0}
  let V : Set (Y × ℝ) := univ ×ˢ Ioo (0:ℝ) B.gamma
  have hP : Measure.map i (rawProduct) = μ.restrict V :=
    sameOutgoingBoundaryProduct_fullCylinder_restriction x d n S hn anchor B
  letI : IsFiniteMeasure lambdaB := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  letI : Measure.IsNegInvariant (volume : Measure ℝ) :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular (volume : Measure ℝ)
  have hi : Measurable i :=
    measurable_id.prodMap (outgoingAcceptedTime_measurableEmbedding B.gamma).measurable
  have hj : Measurable j := measurable_id.prodMap measurable_neg
  have hJ : Measure.map j μ = μ := by
    change Measure.map (Prod.map (id : Y → Y) (Neg.neg : ℝ → ℝ)) _ = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_neg,Measure.map_id,Measure.map_neg_eq_self]
  have hmU : MeasurableSet U := MeasurableSet.univ.prod isOpen_Ioo.measurableSet
  have hpre : j ⁻¹' U = V := by
    ext q
    change (q.1 ∈ (univ : Set Y) ∧ -B.gamma < -q.2 ∧ -q.2 < 0) ↔
      (q.1 ∈ (univ : Set Y) ∧ 0 < q.2 ∧ q.2 < B.gamma)
    constructor
    · rintro ⟨hy,hL,hR⟩
      exact ⟨hy,neg_lt_zero.mp hR,neg_lt_neg_iff.mp hL⟩
    · rintro ⟨hy,hL,hR⟩
      exact ⟨hy,neg_lt_neg hR,neg_lt_zero.mpr hL⟩
  have hN : Measure.map (j ∘ i) (rawProduct) = μ.restrict U := by
    rw [← Measure.map_map hj hi,hP,← hpre,← Measure.restrict_map hj hmU,hJ]
  have hK : range k = (U ∪ Z) ∪ V := by
    ext q
    constructor
    · rintro ⟨p,rfl⟩
      rcases lt_trichotomy p.2.val 0 with h | h | h
      · exact Or.inl (Or.inl ⟨mem_univ _,p.2.property.1,h⟩)
      · exact Or.inl (Or.inr ⟨mem_univ _,h⟩)
      · exact Or.inr ⟨mem_univ _,h,p.2.property.2⟩
    · have hβ : 0 < B.gamma := B.gamma_pos
      rintro ((⟨_,hL,hN⟩ | ⟨_,hZ⟩) | ⟨_,hP,hR⟩)
      · exact ⟨(q.1,⟨q.2,hL,by linarith⟩),rfl⟩
      · have h := Set.mem_singleton_iff.mp hZ
        exact ⟨(q.1,⟨q.2,by linarith,by linarith⟩),rfl⟩
      · exact ⟨(q.1,⟨q.2,by linarith,hR⟩),rfl⟩
  have hUZ : Disjoint U Z := by
    apply Set.disjoint_left.mpr
    intro q hu hz
    have he : q.2 = 0 := Set.mem_singleton_iff.mp hz.2
    exact (lt_irrefl (0:ℝ)) (he ▸ hu.2.2)
  have hUV : Disjoint (U ∪ Z) V := by
    apply Set.disjoint_left.mpr
    rintro q (hu | hz) hv
    · exact (not_lt_of_ge hv.2.1.le) hu.2.2
    · have he : q.2 = 0 := Set.mem_singleton_iff.mp hz.2
      exact (lt_irrefl (0:ℝ)) (he ▸ hv.2.1)
  have hzμ : μ.restrict Z = 0 := by
    apply Measure.restrict_eq_zero.mpr
    change ((lambdaB).prod (volume : Measure ℝ)) ((univ : Set Y) ×ˢ ({0} : Set ℝ)) = 0
    rw [Measure.prod_prod,Real.volume_singleton,mul_zero]
  have hmV : MeasurableSet V := MeasurableSet.univ.prod isOpen_Ioo.measurableSet
  have hmZ : MeasurableSet Z := MeasurableSet.univ.prod (isClosed_singleton.measurableSet)
  have hk := signedWindowReal_embed x d n hn S anchor B
  apply hk.map_injective
  rw [Measure.map_add _ _ hk.measurable,
    Measure.map_map hk.measurable (negativeAccepted_measurable x d n hn S anchor B),
    Measure.map_map hk.measurable (positiveAccepted_measurable x d n hn S anchor B),
    hk.map_comap,hK,Measure.restrict_union hUV hmV,Measure.restrict_union hUZ hmZ,hzμ,add_zero]
  change Measure.map (j ∘ i) (rawProduct) + Measure.map i (rawProduct) =
    μ.restrict U + μ.restrict V
  rw [hN,hP]

/-- The same original complete signed native chart carries precisely the
unscaled Y-by-real Lebesgue product, restricted to its literal clock interval. -/
theorem actualGG40NativeSeamMeasure_signed_product (hS : S.GeometryConditions) :
    (actualGG40NativeSeamMeasure x d n hn S anchor B).restrict
      (actualGG40SignedCorridor x d n hn S anchor B) =
    Measure.map (actualGG40SignedWindowParameter x d n hn S anchor B)
      (Measure.comap (signedWindowReal x d n hn S anchor B)
        ((lambdaB).prod (volume : Measure ℝ))) := by
  rw [actualGG40NativeSeamMeasure_signed x d n hn S anchor B hS,
    ← exact_signed_time_product x d n hn S anchor B,
    Measure.map_add _ _ (signedWindowParameter_measurable x d n hn S anchor B),
    Measure.map_map (signedWindowParameter_measurable x d n hn S anchor B)
      (negativeAccepted_measurable x d n hn S anchor B),
    Measure.map_map (signedWindowParameter_measurable x d n hn S anchor B)
      (positiveAccepted_measurable x d n hn S anchor B)] <;> rfl

#print axioms actualGG40NativeSeamMeasure
#print axioms actualGG40NativeSeamMeasure_positive
#print axioms actualGG40NativeSeamMeasure_negative
#print axioms actualGG40NativeSeamMeasure_zero
#print axioms actualGG40NativeSeamMeasure_signed
#print axioms actualGG40NativeSeamMeasure_signed_product
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OutgoingAuxiliary
