import K036IncomingMassChart

/-! The incoming native cap mass at order zero is the restriction of the
actual compact source energy to the incoming cap. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12288
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

namespace Knot036.Neck
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators ENNReal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingPhysicalMeasure001 SourceActualTwoCapMeasurePartition
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingMeasure P037OriginalFlat P039FlatSignedSource
open P043NativeTensorAlgebra NativeFiniteJets P043GlobalOrderedChannelEnergy
open P043GlobalCompactCapsSourceBound

private theorem incoming_integrate_restrictions {I N X : Type*}
    [MeasurableSpace I] [MeasurableSpace N] [MeasurableSpace X]
    (left : I → N) (post : I → X) (U : Set X) (hl : MeasurableEmbedding left)
    (hp : Measurable post) (κ : Measure I) (ν : Measure N) (μ : Measure X)
    (hν : ν.restrict (range left) = Measure.map left κ)
    (hμ : μ.restrict U = Measure.map post κ)
    (a : N → ℝ) (b : X → ℝ) (hb : StronglyMeasurable b)
    (hz : ∀ p ∉ range left, a p = 0) (hpoint : ∀ p, a (left p) = b (post p)) :
    (∫ p, a p ∂ν) = ∫ p in U, b p ∂μ := by
  calc
    (∫ p, a p ∂ν) = ∫ p in range left, a p ∂ν := by
      rw [← setIntegral_univ (f := a) (μ := ν)]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ _) (fun p hp => hz p hp.2)
    _ = ∫ p, a (left p) ∂κ := by
      rw [hν]
      exact hl.integral_map a
    _ = ∫ p, b (post p) ∂κ := integral_congr_ae (Eventually.of_forall hpoint)
    _ = ∫ p in U, b p ∂μ := by
      rw [hμ]
      exact (integral_map_of_stronglyMeasurable hp hb).symm

private theorem incoming_scale_restriction {I X : Type*}
    [MeasurableSpace I] [MeasurableSpace X] (f : I → X) (hf : Measurable f)
    (k : ℝ≥0∞) (ν : Measure X) (κ : Measure I)
    (h : ν.restrict (range f) = Measure.map f κ) :
    (k • ν).restrict (range f) = Measure.map f (k • κ) := by
  rw [Measure.restrict_smul, h, Measure.map_smul _ hf.aemeasurable]

private theorem incoming_map_restriction {I X : Type*}
    [MeasurableSpace I] [MeasurableSpace X] (f : I → X) (g : I → I)
    (hf : Measurable f) (hg : Measurable g)
    (k : ℝ≥0∞) (μ : Measure X) (κ : Measure I)
    (h : μ.restrict (range f) = Measure.map f (k • Measure.map g κ)) :
    μ.restrict (range f) = Measure.map (fun a => f (g a)) (k • κ) := by
  have hs : Measure.map g (k • κ) = k • Measure.map g κ :=
    Measure.map_smul _ hg.aemeasurable
  exact h.trans ((congrArg (Measure.map f) hs.symm).trans (Measure.map_map hf hg))

open P036OriginalTargetDensity in
private theorem incoming_channel_integral {I Y : Type*}
    [MeasurableSpace I] [MeasurableSpace Y]
    (D : OriginalNativeAnalyticChannel.{_,_}) (s : D.SourceCore)
    (left : I → Y) (post : I → D.Base) (U : Set D.Base)
    (hl : MeasurableEmbedding left) (hp : Measurable post)
    (κ : Measure I) (ν : Measure Y)
    (hν : ν.restrict (range left) = Measure.map left κ)
    (hμ : D.measure.restrict U = Measure.map post κ)
    (a : Y → ℝ) (hz : ∀ p ∉ range left, a p = 0)
    (hpoint : ∀ p, a (left p) = energy D 1 0 s (post p)) :
    (∫ p, a p ∂ν) ≤ ‖D.sourceInsertion 0 s‖ ^ 2 := by
  have hMass := incoming_integrate_restrictions left post U hl hp κ ν D.measure hν hμ
    a (energy D 1 0 s) (energy_continuous D 1 0 s).stronglyMeasurable hz hpoint
  have hWhole : (∫ p in U, energy D 1 0 s p ∂D.measure) ≤ ∫ p, energy D 1 0 s p ∂D.measure :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (energy_nonneg D 1 0 s))
      (energy_integrable D 1 0 s)
  exact le_of_eq_of_le hMass (le_of_le_of_eq hWhole
    (P043ChannelMeasureTransport.source_norm_sq_integral D 0 s).symm)

open P036OriginalTargetDensity in
private theorem incoming_chart_transfer
    (D : OriginalNativeAnalyticChannel.{_,_}) (Q : OriginalNativeAnalyticChannel.{_,_})
    (base core : D.SourceCore) (a : Q.SourceCore)
    (i : D.atlas.Chart) (z : D.atlas.Model) (hz : z ∈ D.atlas.domain i)
    (p : D.Base) (hp : D.atlas.projection i z = p) (hb : base = core)
    (j : Q.atlas.Chart) (y : Q.atlas.Model) (hy : y ∈ Q.atlas.domain j)
    (q : Q.Base) (hq : Q.atlas.projection j y = q)
    (r b : ℝ) (hr : r = b) (t : ℝ) (ht : energy Q 1 0 a q = t)
    (hjet : nativeJetEnergy D.connection D.metric base 0 i z =
      r ^ 2 * nativeJetEnergy Q.connection Q.metric a 0 j y) :
    b ^ 2 * t = energy D 1 0 core p := by
  have hD := (congrArg (energy D 1 0 base) hp).symm.trans (energy_read D 1 0 base i z hz)
  have hQ := (energy_read Q 1 0 a j y hy).symm.trans
    ((congrArg (energy Q 1 0 a) hq).trans ht)
  have hScaled := congrArg₂ (fun c e : ℝ => c ^ 2 * e) hr hQ
  exact (hD.trans (hjet.trans hScaled)).symm.trans
    (congrArg (fun s : D.SourceCore => energy D 1 0 s p) hb)

private theorem incoming_cut_support {Y : Type*} (U : Set Y) (b e : Y → ℝ)
    (h : ∀ p ∉ U, b p = 0) : ∀ p ∉ U, b p ^ 2 * e p = 0 := by
  intro p hp
  rw [h p hp, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "rate" => effectiveRate (reducible := fun _ => True) (delta := S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local notation "CC" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "QI" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀) false
local notation "ON" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor w.B
  (rate false) (μ₀ false)
local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "gC" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "Inc" => P043GlobalCompactIncomingEnergy.inclusion x d n S
local notation "castBall" => incomingNativeBallMap n
local notation "capVol" =>
  ((n : ℝ≥0∞)⁻¹ • incomingActualMetricVolume x d S hn : Measure incomingCapBall)

variable (nI : (P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
    (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
    (reducible:=fun _ => True)
    (mu:=fun side => -effectiveRate (reducible:=fun _ => True) (delta:=S.delta) side) false).SourceCore)
  (nO : (P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
    (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
    (reducible:=fun _ => True)
    (mu:=fun side => -effectiveRate (reducible:=fun _ => True) (delta:=S.delta) side) true).SourceCore)

local notation "oldN" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26 nI
local notation "coreC" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 nI nO
local notation "N" => ActualIncomingNativeCap x d
local notation "F" => family x d n S hn anchor w hS hAb pos hR D26 hphi μ₀ nI nO
local notation "J" => Normalized809Index x d n S
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "i0" => (0 : Fin (w.Q.D7.charts.finite.size + 1))




theorem incoming_mass_read (a : incomingCapBall) : letI := ICS
    gN (capPoint x d a)^2 * energy ON 1 0 oldN (capPoint x d a) =
      energy CC 1 0 coreC (Inc (castBall a)) := by
  letI := ICS
  let j : J := .inr (.inl a)
  have ha : a.val ∈ (D7 j).native.domain i0 := (Geometry.GG02.incoming863_chart_geometry a).2.2.1
  have hCenter : P030ExactHodge.incomingOriginalChart a a.val = a := by
    have hChart := Incoming809.incoming949_chart_exact a
    have hSource := Eq.mpr (congrArg (fun dom : Set E4 => a.val ∈ dom) hChart.1) a.property
    exact Subtype.ext (hChart.2.2 a.val hSource)
  have hProjection : (D7 j).native.projection i0 a.val = Inc (castBall a) :=
    congrArg (fun b : incomingCapBall => Inc (castBall b)) hCenter
  have hCover := w.Q.D7.native.covers (Inc (castBall a))
  let i := Classical.choose hCover
  have hPoint := Classical.choose_spec hCover
  let z := Classical.choose hPoint
  have hData := Classical.choose_spec hPoint
  have hz := hData.1
  have hzProjection := hData.2
  let data := F
  let src := data.value
  let srcSmooth := data.smooth
  let srcCov := fun {a b : J} (A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta a b) z hz v =>
    data.covariant A z hz v
  let base := P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR
    1 src srcSmooth (@srcCov)
  have hBase : base = coreC := by
    p053_kernel_application (core_eq x d n S hn anchor w hS hAb pos hR D26 hphi μ₀ nI nO) []
  let r := gC ((D7 j).native.projection i0 a.val)
  have hr : r = gN (capPoint x d a) :=
    (congrArg gC hProjection).trans
      (P043RotationIncomingCapCutoff.g_cap x d n S hn anchor w.B a).symm
  have hLocal : nativeJetEnergy (CC).connection (CC).metric base 0 i z =
      r ^ 2 * nativeJetEnergy (QI).connection (QI).metric nI 0 () a.val := by
    p053_kernel_application (incoming_mass_chart x d n hn S hS hAb pos anchor w hR D26)
      [(1 : ℕ), nI, src, srcSmooth, (@srcCov),
       family_incoming x d n S hn anchor w hS hAb pos hR D26 hphi μ₀ nI nO,
       i, z, hz, a, a.val, ha, hzProjection.trans hProjection.symm]
  have hRadial : radialHomeomorph x d (capPoint x d a) = a.val := by
    exact radialHomeomorph_cap ..
  have hQProjection : (QI).atlas.projection () a.val =
      physicalProjection x d n (capPoint x d a) :=
    (congrArg ((QI).atlas.projection ()) hRadial).symm.trans
      (P043IncomingPhysicalAtlas.projection_original x d n (capPoint x d a))
  have hAtNative := P043GlobalIncomingEnergy.source_energy_read x d n hn S hS hAb anchor
    w.B D26 (rate false) (μ₀ false) 0 nI (capPoint x d a)
  p053_kernel_application (incoming_chart_transfer CC QI)
    [base, coreC, nI, i, z, hz, Inc (castBall a), hzProjection, hBase,
     (), a.val, mem_univ a.val, physicalProjection x d n (capPoint x d a), hQProjection,
     r, gN (capPoint x d a), hr, energy ON 1 0 oldN (capPoint x d a), hAtNative, hLocal]

private theorem incoming_native_restrict :
    (ON).measure.restrict (range (capPoint x d)) = Measure.map (capPoint x d) capVol := by
  have hCap : Measurable (capPoint x d) := (capPoint_isOpenEmbedding x d).continuous.measurable
  have hBase := P037IncomingMeasure.nativeMeasure_cap x d n hn S hS
  p053_kernel_application (incoming_scale_restriction (capPoint x d) hCap)
    [((n : ℝ≥0∞)⁻¹), P037IncomingMeasure.nativeMeasure x d n hn S hS,
      incomingActualMetricVolume x d S hn, hBase]

theorem incoming_mass : letI := ICS
    (∫ p, gN p ^ 2 * energy ON 1 0 oldN p ∂(ON).measure) ≤
      ‖(CC).sourceInsertion 0 coreC‖ ^ 2 := by
  letI := ICS
  let cap := capPoint x d
  let close := fun a : incomingCapBall => Inc (castBall a)
  let f := fun p : N => gN p ^ 2 * energy ON 1 0 oldN p
  let ν : Measure N := (ON).measure
  have hCap : MeasurableEmbedding cap := (capPoint_isOpenEmbedding x d).measurableEmbedding
  have hInc : Measurable Inc :=
    (P043GlobalCompactIncomingEnergy.inclusion_embedding x d n S).continuous.measurable
  have hBall : Measurable castBall := (incomingNativeBallMap n).continuous.measurable
  have hClose : Measurable close := hInc.comp hBall
  have hCut : ∀ p ∉ range cap, f p = 0 := by
    p053_kernel_application (incoming_cut_support (range cap))
      [gN, energy ON 1 0 oldN, P043RotationCapCutoffZeros.incoming_outside x d n S hn anchor w.B]
  have hRestrict : w.Q.mu.restrict (range Inc) = Measure.map close capVol := by
    p053_kernel_application (incoming_map_restriction Inc castBall hInc hBall)
      [((n : ℝ≥0∞)⁻¹), w.Q.mu, incomingActualMetricVolume x d S hn,
       P043CompactPhysicalMeasureReadback.incoming x d n S hn anchor w]
  have hNative := incoming_native_restrict x d n hn S hS hAb anchor w
  p053_kernel_application (incoming_channel_integral (I := incomingCapBall) (Y := N) CC)
    [coreC, cap, close, range Inc, hCap, hClose, capVol, ν, hNative, hRestrict, f, hCut,
     incoming_mass_read x d n hn S hS hAb pos anchor w hR D26 hphi nI nO]

#print axioms incoming_mass_read
#print axioms incoming_mass
end Knot036.Neck
end
