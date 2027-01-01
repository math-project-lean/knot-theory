import P037MetricSmooth
import P037OutgoingAuxiliaryAtlas

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingMetric
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037MetricGluing P037OpenPartial P037OutgoingAtlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]

local notation "Y" => OutgoingBoundary x d n
local notation "U" => nativeAuxCapInterior x d n
local notation "Neg" => Y × gg40NegativeTime B.gamma
local notation "Tail" => Y × gg40SignedTailTime B.gamma
local notation "K" => (modelWithCornersEuclideanHalfSpace 4)
local notation "J" => OutgoingNativeProductModel

local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) := capFilledIsManifold x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

/-- The old cap tensor is read literally on the unchanged full cap interior. -/
def capMetric (p : U) : E4 →L[ℝ] E4 →L[ℝ] ℝ := B.g p.val

/-- The shortened signed tail uses the same complete original boundary metric. -/
def tailMetric (p : Tail) : Model →L[ℝ] Model →L[ℝ] ℝ :=
  productForm (outgoingBoundaryMetric x d n hn B.g p.1)

theorem capMetric_symmetric (p : U) (v w : E4) :
    capMetric x d n hn S anchor B p v w = capMetric x d n hn S anchor B p w v :=
  B.cap_symmetric p.val v w

theorem capMetric_positive (p : U) (v : E4) (hv : v ≠ 0) :
    0 < capMetric x d n hn S anchor B p v v := B.cap_positive p.val v hv

theorem tailMetric_symmetric (p : Tail) (v w : Model) :
    tailMetric x d n hn S anchor B p v w = tailMetric x d n hn S anchor B p w v :=
  productForm_symm _ (originalBoundaryMetric_symmetric x d n hn B.g B.cap_symmetric _) v w

theorem tailMetric_positive (p : Tail) (v : Model) (hv : v ≠ 0) :
    0 < tailMetric x d n hn S anchor B p v v :=
  productForm_pos _ (originalBoundaryMetric_positive x d n hn B.g B.cap_positive _) v hv

theorem capMetric_quadratic_smooth : ContMDiff (K).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle K U => capMetric x d n hn S anchor B z.proj z.snd z.snd) := by
  have h := B.cap_quadratic_smooth.comp
    ((contMDiff_subtype_val (I := K) («U» := U) (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp))
  convert h using 1
  funext z
  change B.g z.proj.val z.snd z.snd = B.g z.proj.val
    (mfderiv K K (Subtype.val : U → CapFilledCarrier x d n) z.proj z.snd)
    (mfderiv K K (Subtype.val : U → CapFilledCarrier x d n) z.proj z.snd)
  rw [GC01.openSubtype_mfderiv_identity]
  rfl

theorem tailMetric_quadratic_smooth : ContMDiff (J).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle J Tail => tailMetric x d n hn S anchor B z.proj z.snd z.snd) :=
  rawProductTensor_quadratic_smooth (gg40SignedTailTime B.gamma)
    (outgoingBoundaryMetric x d n hn B.g)
    (outgoingBoundaryMetric_quadratic_smooth x d n hn B.g B.cap_quadratic_smooth)

theorem capMetric_chart_smooth (i : U) :
    ContDiffOn ℝ ∞ (chartTensor K (capMetric x d n hn S anchor B) (capChart x d n hn i))
      (capChart x d n hn i).target :=
  chartTensor_smooth_of_quadratic K _ (capMetric_symmetric x d n hn S anchor B)
    (capMetric_quadratic_smooth x d n hn S anchor B) _

theorem tailMetric_chart_smooth (i : OutgoingChartIndex x d n hn × ℝ) :
    ContDiffOn ℝ ∞ (chartTensor J (tailMetric x d n hn S anchor B)
      (tailChart x d n hn S anchor B i)) (tailChart x d n hn S anchor B i).target :=
  chartTensor_smooth_of_quadratic J _ (tailMetric_symmetric x d n hn S anchor B)
    (tailMetric_quadratic_smooth x d n hn S anchor B) _

/-- The actual signed cap leg has the original cap derivative in every slot. -/
theorem negativeCap_derivative (z : Neg) :
    mfderiv J K (negativeCap x d n hn S anchor B hS) z =
      mfderiv J K (actualGG40SignedNegativeCap x d n hn S anchor B) z := by
  have hz : z ∈ (negativeCap x d n hn S anchor B hS).source := by
    rw [negativeCap_source];trivial
  have hd := mfderiv_comp z
    (((contMDiff_subtype_val (I := K) («U» := U) (n := ∞))
      (negativeCap x d n hn S anchor B hS z)).mdifferentiableAt (by simp))
    ((negativeCap x d n hn S anchor B hS).mdifferentiableAt (by simp) hz)
  rw [GC01.openSubtype_mfderiv_identity] at hd
  change (mfderiv J K ((Subtype.val : U → CapFilledCarrier x d n) ∘ negativeCap x d n hn S anchor B hS) z : Model →L[ℝ] E4) =
    mfderiv J K (negativeCap x d n hn S anchor B hS) z at hd
  have he : (Subtype.val : U → CapFilledCarrier x d n) ∘ negativeCap x d n hn S anchor B hS =
      actualGG40SignedNegativeCap x d n hn S anchor B := by
    funext p
    exact negativeCap_value x d n hn S anchor B hS p
  rw [he] at hd
  exact hd.symm

private theorem productInclusion_derivative (T : TopologicalSpace.Opens ℝ) (hT : Nonempty T)
    (z : Y × T) : mfderiv J J (productOpenInclusion 𝓘(ℝ,BoundaryCoord) T hT) z =
      ContinuousLinearMap.id ℝ Model := by
  change mfderiv J J (Prod.map (id : Y → Y) (Subtype.val : T → ℝ)) z = _
  rw [mfderiv_prodMap mdifferentiableAt_id
      (((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) («U» := T) (n := ∞)) z.2).mdifferentiableAt (by simp)),
    mfderiv_id,GC01.openSubtype_mfderiv_identity]
  rfl

/-- The inclusion of the shorter signed overlap changes neither tangent slot. -/
theorem negativeTail_derivative (z : Neg) :
    mfderiv J J (negativeTail x d n hn S anchor B) z = ContinuousLinearMap.id ℝ Model := by
  let iT := productOpenInclusion (M := Y) 𝓘(ℝ,BoundaryCoord) (gg40SignedTailTime B.gamma)
    (signedTime_nonempty x d n hn S anchor B)
  let iN := productOpenInclusion (M := Y) 𝓘(ℝ,BoundaryCoord) (gg40NegativeTime B.gamma)
    (negativeTime_nonempty x d n hn S anchor B)
  have he : iT ∘ negativeTail x d n hn S anchor B = iN := by
    funext p
    rw [Function.comp_apply,negativeTail_value]
    rfl
  have hz : z ∈ (negativeTail x d n hn S anchor B).source := by rw [negativeTail_source];trivial
  have hq : negativeTail x d n hn S anchor B z ∈ iT.source := by rw [productOpenInclusion_source];trivial
  have hc := mfderiv_comp z (iT.mdifferentiableAt (by simp) hq)
    ((negativeTail x d n hn S anchor B).mdifferentiableAt (by simp) hz)
  rw [he] at hc
  change mfderiv J J iN z = (mfderiv J J iT (negativeTail x d n hn S anchor B z)).comp
    (mfderiv J J (negativeTail x d n hn S anchor B) z) at hc
  rw [productInclusion_derivative x d n,productInclusion_derivative x d n] at hc
  change ContinuousLinearMap.id ℝ Model = mfderiv J J (negativeTail x d n hn S anchor B) z at hc
  exact hc.symm

/-- Original same-B two-slot equality, expressed on the true atlas overlap. -/
theorem overlap_metric (p : U) (hp : p ∈ (overlap x d n hn S anchor B hS).source)
    (v w : E4) :
    tailMetric x d n hn S anchor B (overlap x d n hn S anchor B hS p)
      (mfderiv K J (overlap x d n hn S anchor B hS) p v)
      (mfderiv K J (overlap x d n hn S anchor B hS) p w) =
      capMetric x d n hn S anchor B p v w := by
  let c := negativeCap x d n hn S anchor B hS
  let t := negativeTail x d n hn S anchor B
  let z := c.symm p
  have hpC : p ∈ c.target := hp.1
  have hzT : z ∈ t.source := hp.2
  have hcp : c z = p := c.right_inv hpC
  have hd (a : E4) : mfderiv K J (overlap x d n hn S anchor B hS) p a =
      mfderiv K J c.symm p a := by
    have hc := mfderiv_comp p (t.mdifferentiableAt (by simp) hzT)
      (c.symm.mdifferentiableAt (by simp) hpC)
    change (mfderiv K J (overlap x d n hn S anchor B hS) p : E4 →L[ℝ] Model) =
      (mfderiv J J t z).comp (mfderiv K J c.symm p) at hc
    have ha := congrArg (fun D : E4 →L[ℝ] Model => D a) hc
    change mfderiv K J (overlap x d n hn S anchor B hS) p a =
      mfderiv J J t z (mfderiv K J c.symm p a) at ha
    exact ha.trans (congrArg (fun D : Model →L[ℝ] Model => D (mfderiv K J c.symm p a))
      (negativeTail_derivative x d n hn S anchor B z))
  have hmetric := actualGG40SignedNegativeCap_metric x d n hn S anchor B hS z
    (mfderiv K J c.symm p v) (mfderiv K J c.symm p w)
  have hcv := partial_right_tangent J K c p hpC v
  have hcw := partial_right_tangent J K c p hpC w
  change mfderiv J K c z (mfderiv K J c.symm p v) = v at hcv
  change mfderiv J K c z (mfderiv K J c.symm p w) = w at hcw
  have hcvA : mfderiv J K (actualGG40SignedNegativeCap x d n hn S anchor B) z
      (mfderiv K J c.symm p v) = v :=
    (congrArg (fun D : Model →L[ℝ] E4 => D (mfderiv K J c.symm p v))
      (negativeCap_derivative x d n hn S anchor B hS z)).symm.trans hcv
  have hcwA : mfderiv J K (actualGG40SignedNegativeCap x d n hn S anchor B) z
      (mfderiv K J c.symm p w) = w :=
    (congrArg (fun D : Model →L[ℝ] E4 => D (mfderiv K J c.symm p w))
      (negativeCap_derivative x d n hn S anchor B hS z)).symm.trans hcw
  rw [hcvA,hcwA] at hmetric
  have hpoint : actualGG40SignedNegativeCap x d n hn S anchor B z = p.val :=
    (negativeCap_value x d n hn S anchor B hS z).symm.trans (congrArg Subtype.val hcp)
  rw [hpoint] at hmetric
  rw [hd v,hd w]
  change productForm (outgoingBoundaryMetric x d n hn B.g (t z).1)
    (mfderiv K J c.symm p v) (mfderiv K J c.symm p w) = B.g p.val v w
  rw [negativeTail_value]
  exact hmetric.symm

/-- The actual outgoing quotient now carries the native positive smooth metric
constructed from the unchanged cap and its same-B product tail. -/
def nativeMetric : NativeMetricData (nativeAtlas x d n hn S anchor B hS) := by
  let C := charts x d n hn S anchor B
  let cov := charts_cover x d n hn S anchor B
  let sm := charts_smooth x d n hn S anchor B hS
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let D := P037SmoothGluing.coverPartialDiffeomorph C cov sm
  let T := gluedTensor K J (capChart x d n hn) (tailChart x d n hn S anchor B)
    (capMetric x d n hn S anchor B) (tailMetric x d n hn S anchor B)
  refine nativeOfCoordinateTensors 𝓘(ℝ,E4) D cov T ?_ ?_ ?_ ?_
  · intro i
    rcases i with i | i
    · exact capMetric_chart_smooth x d n hn S anchor B i
    · exact tailMetric_chart_smooth x d n hn S anchor B i
  · intro i z _ v w
    exact gluedTensor_symmetric K J (capChart x d n hn) (tailChart x d n hn S anchor B)
      (capMetric x d n hn S anchor B) (tailMetric x d n hn S anchor B)
      (capMetric_symmetric x d n hn S anchor B) (tailMetric_symmetric x d n hn S anchor B) i z v w
  · intro i z hz v hv
    rcases i with i | i
    · exact chartTensor_positive K _ (capMetric_positive x d n hn S anchor B) _ z hz v hv
    · exact chartTensor_positive J _ (tailMetric_positive x d n hn S anchor B) _ z hz v hv
  · intro i j z hz v w
    let F := liftedChartFamily K J (capChart x d n hn) (tailChart x d n hn S anchor B)
      (leftInclusion (outgoingActualNativeOverlap x d n hn))
      (actualGG40SignedTailPosting x d n hn S anchor B)
      (leftInclusion_isOpenEmbedding _) (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B)
    have hC : F = C := by
      funext a
      cases a <;> rfl
    change z ∈ ((C i).symm.trans (C j)).source at hz
    change T j (((C i).symm.trans (C j)) z)
      (fderiv ℝ ((C i).symm.trans (C j)) z v)
      (fderiv ℝ ((C i).symm.trans (C j)) z w) = T i z v w
    rw [←hC] at hz ⊢
    exact liftedTensor_covariant K J (overlap x d n hn S anchor B hS)
      (capChart x d n hn) (tailChart x d n hn S anchor B)
      (leftInclusion (outgoingActualNativeOverlap x d n hn))
      (actualGG40SignedTailPosting x d n hn S anchor B)
      (leftInclusion_isOpenEmbedding _) (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B)
      (overlap_bridge x d n hn S anchor B hS)
      (capMetric x d n hn S anchor B) (tailMetric x d n hn S anchor B)
      (overlap_metric x d n hn S anchor B hS) i j z hz v w

#print axioms capMetric_quadratic_smooth
#print axioms tailMetric_quadratic_smooth
#print axioms negativeCap_derivative
#print axioms negativeTail_derivative
#print axioms overlap_metric
#print axioms nativeMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingMetric
