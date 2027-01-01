import P043WeightedOriginalCores
import P043N01SameQActiveWeights
import P043RotationNoncap
import P043RotationPhysicalCutoffCover
import P043OrdinaryPhysicalCoverage

/-! On every active original-to-compact f entry the exact N01 weights
agree. Hence the actual normal and ordinary tensor copies commute with
the original coefficient-to-physical core multiplication in every rank. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedCompactOriginalRead
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG02.Reentry996 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open P037SameWitness P026Ordinary P043RotationPhysicalCutoff GG39bOriginalNative
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P043OriginalWeight P043WeightedOriginalCores
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : Paired x d n S hn anchor) (hS : S.GeometryConditions)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "weightC" => P043CompactWeight.pairedCompactWeight x d n S hn hS anchor w hphi mu
local notation "weightA" => originalBaseWeight S hphi
local notation "cut" => fC x d n S hn anchor w.B

theorem active_weight (q : capAttachmentOriginalPiece x d S.completion)
    (hf : cut (copy x d n S q)≠0) :
    (weightC).val (copy x d n S q)=(weightA).val q.val := by
  have hSupport := f_support x d n S hn anchor w.B (subset_tsupport cut hf)
  let p : capAttachmentOriginalPiece x d S.completion := Classical.choose hSupport
  have hp : KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk p.val < 2+2*w.B.gamma/3 :=
    (Classical.choose_spec hSupport).1
  have he : copy x d n S p = copy x d n S q :=
    (Classical.choose_spec hSupport).2
  have hpq : p=q := (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective he
  rw [hpq] at hp
  apply P043N01SameQActiveWeights.compact_original_active x d n S hn hS anchor w hphi mu q
  change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk q.val<2+2*w.B.gamma/3 at hp
  linarith [show 0 < w.B.gamma from w.B.gamma_pos]

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

set_option maxHeartbeats 1000000 in
theorem normal_weight (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (z : E4) (hz : z∈(retained809NormalizedChart x d n S hn w.Q.D7.charts.beta p a).domain)
    (hf : cut ((retained809NormalizedChart x d n S hn w.Q.D7.charts.beta p a).projection z)≠0) :
    P043RotationRetained.ordered x d n S p a R (orderedWeight S hphi R s) z=
      (weightC).val ((retained809NormalizedChart x d n S hn w.Q.D7.charts.beta p a).projection z) •
        P043RotationRetained.ordered x d n S p a R s z := by
  let gauge := retained950NativeGauge (retained984Weight x d n S p a.val)
  have hRead := retained996_readback x d n S hn w.Q.D7.charts.beta p a z hz
  have hsrc : gauge.symm z ∈ retained949Domain x d n S p := Classical.choose hRead
  have hproj := (Classical.choose_spec hRead).1
  let q : capAttachmentOriginalPiece x d S.completion :=
    ⟨uniformizingMap S.completion n (S.atlas.charts p).chart (gauge.symm z),hsrc.2⟩
  have hproj' : (retained809NormalizedChart x d n S hn w.Q.D7.charts.beta p a).projection z=
      copy x d n S q := hproj
  have hfq : cut (copy x d n S q) ≠ 0 :=
    fun hzero => hf ((congrArg cut hproj').trans hzero)
  have hw := active_weight x d n S hn anchor w hS hphi mu q hfq
  apply ContinuousMultilinearMap.ext
  intro v
  have hLeft := P043RotationRetained.ordered_slots x d n S p a R
    (orderedWeight S hphi R s) z v
  have hRight := P043RotationRetained.ordered_slots x d n S p a R s z v
  have hWeight := orderedWeight_value S hphi R s (.inl p) (gauge.symm z)
  have hWeightSlots := DFunLike.congr_fun hWeight (fun j : Fin r => gauge.symm (v j))
  have hWeightSmul := ContinuousMultilinearMap.smul_apply
    (s.val (.inl p) (gauge.symm z))
    ((weightA).val (originalNativeProjection S (.inl p) (gauge.symm z)))
    (fun j : Fin r => gauge.symm (v j))
  have hOriginalPoint : originalNativeProjection S (.inl p) (gauge.symm z) = q.val := rfl
  have hScalar :
      (weightA).val (originalNativeProjection S (.inl p) (gauge.symm z)) =
        (weightC).val ((retained809NormalizedChart x d n S hn w.Q.D7.charts.beta p a).projection z) :=
    (congrArg (weightA).val hOriginalPoint).trans
      (((congrArg (weightC).val hproj').trans hw).symm)
  have hScale := congrArg
    (fun c : ℝ => c • s.val (.inl p) (gauge.symm z) (fun j : Fin r => gauge.symm (v j)))
    hScalar
  have hRightScale := congrArg
    (fun t : AdjointModel =>
      (weightC).val ((retained809NormalizedChart x d n S hn w.Q.D7.charts.beta p a).projection z) • t)
    hRight.symm
  have hOuterSmul := ContinuousMultilinearMap.smul_apply
    (P043RotationRetained.ordered x d n S p a R s z)
    ((weightC).val ((retained809NormalizedChart x d n S hn w.Q.D7.charts.beta p a).projection z)) v
  exact hLeft.trans
    (hWeightSlots.trans
      (hWeightSmul.trans
        (hScale.trans (hRightScale.trans hOuterSmul.symm))))


set_option maxHeartbeats 1000000 in
theorem ordinary_weight (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (z : E4) (hz : z∈(retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).domain)
    (hf : cut ((retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z)≠0) :
    P043RotationOrdinary.ordered x d n S R (orderedWeight S hphi R s) q a z=
      (weightC).val ((retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z) •
        P043RotationOrdinary.ordered x d n S R s q a z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have hProjection := P043OrdinaryPhysicalCoverage.point_projection x d n S w.Q.D7.charts.beta q a z hz
  let p : capAttachmentOriginalPiece x d S.completion := Classical.choose hProjection
  have hp : p.val = (ordinaryPoint x d S q a z).val :=
    (Classical.choose_spec hProjection).1
  have hproj :
      (retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z =
        copy x d n S p :=
    (Classical.choose_spec hProjection).2
  have hfp : cut (copy x d n S p) ≠ 0 :=
    fun hzero => hf ((congrArg cut hproj).trans hzero)
  have hw := active_weight x d n S hn anchor w hS hphi mu p hfp
  have hw' : (weightC).val ((retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z)=
      S.weight (ordinaryPoint x d S q a z) := by
    exact (congrArg (weightC).val hproj).trans
      (hw.trans ((congrArg (weightA).val hp).trans
        (KnotHolonomy.P043OriginalWeight.originalBaseWeight_readback S hphi
          (ordinaryPoint x d S q a z))))
  apply ContinuousMultilinearMap.ext
  intro v
  have hWeightedSlots := P043RotationOrdinary.ordered_slots
    x d n S R (orderedWeight S hphi R s) q a z v
  have hOriginalSlots := P043RotationOrdinary.ordered_slots
    x d n S R s q a z v
  let physicalPoint := ordinaryPoint x d S q a z
  let derivativeSlots := fun j : Fin r =>
    mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j)
  let originalFrame := (actualOriginalFrame S.bundle physicalPoint).symm
  have hPhysicalTensor := orderedWeight_physical S hphi R s physicalPoint
  have hPhysicalEvaluation := DFunLike.congr_fun hPhysicalTensor derivativeSlots
  have hPhysicalSmul :
      ((S.weight physicalPoint) • physicalTensor S R s physicalPoint) derivativeSlots =
        (S.weight physicalPoint) • physicalTensor S R s physicalPoint derivativeSlots :=
    ContinuousMultilinearMap.smul_apply
      (physicalTensor S R s physicalPoint) (S.weight physicalPoint) derivativeSlots
  have hFramed := congrArg (fun value => originalFrame value)
    (hPhysicalEvaluation.trans hPhysicalSmul)
  have hFrameSmul := LinearIsometryEquiv.map_smul (e := originalFrame)
    (S.weight physicalPoint) (physicalTensor S R s physicalPoint derivativeSlots)
  have hPhysicalScalar := congrArg
    (fun c : ℝ => c • originalFrame (physicalTensor S R s physicalPoint derivativeSlots)) hw'.symm
  have hOriginalScaled := congrArg
    (fun value : AdjointModel =>
      (weightC).val ((retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z) • value)
    hOriginalSlots.symm
  have hOutputSmul := ContinuousMultilinearMap.smul_apply
    (P043RotationOrdinary.ordered x d n S R s q a z)
    ((weightC).val ((retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection z)) v
  have hEvaluation := hWeightedSlots.trans
    (hFramed.trans (hFrameSmul.trans
      (hPhysicalScalar.trans (hOriginalScaled.trans hOutputSmul.symm))))
  exact hEvaluation


theorem noncap_weight (j : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain)
    (hf : cut ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z)≠0) :
    P043RotationNoncap.ordered x d n S R (orderedWeight S hphi R s) j z=
      (weightC).val ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
        P043RotationNoncap.ordered x d n S R s j z := by
  rcases j with ⟨p,a⟩ | ⟨q,a⟩
  · exact normal_weight x d n S hn anchor w hS hphi mu R s p a z hz hf
  · exact ordinary_weight x d n S hn anchor w hS hphi mu R s q a z hz hf

#print axioms active_weight
#print axioms noncap_weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedCompactOriginalRead
