import P043RotationRetained

/-! A retained normal-arrow is conjugated by its two unchanged 950 gauges
to a literal OriginalNativeArrow. The original core compatibility can
therefore be applied on the full domains, including branch points. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRetainedArrows
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026GG28RetainedGlue

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
  {p q : Completion.Surface d.disk}
  {a : retained949Domain x d n S p} {b : retained949Domain x d n S q}

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (A : FixedArrow x d n S hn β p q a b)
local notation "Lp" => A.sourceGauge
local notation "Lq" => A.targetGauge

def baseConjugate : OpenPartialHomeomorph E4 E4 :=
  ((Lp).toHomeomorph.transOpenPartialHomeomorph A.base).transHomeomorph
    (Lq).symm.toHomeomorph

theorem baseConjugate_apply (z : E4) :
    baseConjugate A z = (Lq).symm (A.base ((Lp) z)) := rfl

theorem baseConjugate_source (z : E4) :
    z ∈ (baseConjugate A).source ↔ (Lp) z ∈ A.base.source := Iff.rfl

theorem baseConjugate_target (z : E4) :
    z ∈ (baseConjugate A).target ↔ (Lq) z ∈ A.base.target := Iff.rfl

theorem source_subset :
    (baseConjugate A).source ⊆ (originalNativeAtlas S).domain (.inl p) := by
  intro z hz
  have h := P043RotationRetained.gauge_mapsTo x d n S hn β p a (A.source hz)
  change (Lp).symm ((Lp) z) ∈ (originalNativeAtlas S).domain (.inl p) at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

theorem target_subset :
    (baseConjugate A).target ⊆ (originalNativeAtlas S).domain (.inl q) := by
  intro z hz
  have h := P043RotationRetained.gauge_mapsTo x d n S hn β q b (A.target hz)
  change (Lq).symm ((Lq) z) ∈ (originalNativeAtlas S).domain (.inl q) at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

theorem projection (z : E4) (hz : z ∈ (baseConjugate A).source) :
    originalNativeProjection S (.inl q) (baseConjugate A z) =
      originalNativeProjection S (.inl p) z := by
  have hs := A.source hz
  have ht := A.target (A.base.map_source hz)
  obtain ⟨hp,hpπ,hpinside,hpgauge⟩ := retained996_readback x d n S hn β p a ((Lp) z) hs
  obtain ⟨hq,hqπ,hqinside,hqgauge⟩ := retained996_readback x d n S hn β q b (A.base ((Lp) z)) ht
  have he := A.projection ((Lp) z) hz
  rw [hpπ,hqπ] at he
  have hv := congrArg Subtype.val (rightInclusion_injective (actualTwoCapOverlap x d S.completion) he)
  change uniformizingMap S.completion n (S.atlas.charts q).chart
      ((Lq).symm (A.base ((Lp) z))) =
    uniformizingMap S.completion n (S.atlas.charts p).chart z
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hv

theorem smooth : ContDiffOn ℝ ∞ (baseConjugate A) (baseConjugate A).source :=
  (Lq).symm.contDiff.comp_contDiffOn
    (A.smooth.comp (Lp).contDiff.contDiffOn (fun _ h => h))

theorem smooth_inverse (hA : ContDiffOn ℝ ∞ A.base.symm A.base.target) :
    ContDiffOn ℝ ∞ (baseConjugate A).symm (baseConjugate A).target :=
  (Lp).symm.contDiff.comp_contDiffOn
    (hA.comp (Lq).contDiff.contDiffOn (fun _ h => h))

def originalArrow (hA : ContDiffOn ℝ ∞ A.base.symm A.base.target) : OriginalNativeArrow S where
  sourceChart := .inl p
  targetChart := .inl q
  change := baseConjugate A
  source_subset := source_subset A
  target_subset := target_subset A
  smooth := smooth A
  smooth_inverse := smooth_inverse A hA
  base_agreement := projection A
  linear := fun z => A.transition ((Lp) z)
  linear_smooth := A.transition_smooth.comp (Lp).contDiff.contDiffOn (fun _ h => h)
  linear_inverse_smooth := A.transition_inverse_smooth.comp (Lp).contDiff.contDiffOn (fun _ h => h)
  actual_transition := by
    intro z w hz hw hbase T
    exact A.transition_actual ((Lp) z.val) hz z w
      ((Lp).symm_apply_apply z.val).symm hw hbase T

theorem originalArrow_derivative (hA : ContDiffOn ℝ ∞ A.base.symm A.base.target)
    (z : E4) (hz : z ∈ A.base.source) (v : E4) :
    originalNativeArrowDerivative S (originalArrow A hA) ((Lp).symm z) ((Lp).symm v) =
      (Lq).symm (fderiv ℝ A.base z v) := by
  have hz' : (Lp).symm z ∈ (baseConjugate A).source := by
    change (Lp) ((Lp).symm z) ∈ A.base.source
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
  have hD := ((A.smooth z hz).contDiffAt (A.base.open_source.mem_nhds hz)).differentiableAt
    (by simp)
  have hD' : HasFDerivAt A.base (fderiv ℝ A.base z) ((Lp) ((Lp).symm z)) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hD.hasFDerivAt
  have hd := ((Lq).symm.hasFDerivAt.comp ((Lp).symm z)
    (hD'.comp ((Lp).symm z) (Lp).hasFDerivAt)).fderiv
  have he := originalNativeArrowDerivative_eq S (originalArrow A hA) ((Lp).symm z) hz'
  change (originalNativeArrowDerivative S (originalArrow A hA) ((Lp).symm z)).toContinuousLinearMap =
    fderivWithin ℝ (baseConjugate A) (baseConjugate A).source ((Lp).symm z) at he
  rw [fderivWithin_of_isOpen (baseConjugate A).open_source hz'] at he
  have he' := congrArg (fun D : E4 →L[ℝ] E4 => D ((Lp).symm v)) (he.trans hd)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using he'

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)

theorem ordered_covariant (hA : ContDiffOn ℝ ∞ A.base.symm A.base.target)
    (s : OriginalCore S r R) (z : E4) (hz : z ∈ A.base.source) (v : Fin r → E4) :
    P043RotationRetained.ordered x d n S q b R s (A.base z)
        (fun j => fderiv ℝ A.base z (v j)) =
      A.transition z (P043RotationRetained.ordered x d n S p a R s z v) := by
  have hz' : (Lp).symm z ∈ (baseConjugate A).source := by
    change (Lp) ((Lp).symm z) ∈ A.base.source
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
  have h := core_arrow S R s (originalArrow A hA) ((Lp).symm z) hz'
    (fun j => (Lp).symm (v j))
  have hv : (fun j => originalNativeArrowDerivative S (originalArrow A hA)
      ((Lp).symm z) ((Lp).symm (v j))) =
      (fun j => (Lq).symm (fderiv ℝ A.base z (v j))) := by
    funext j
    exact originalArrow_derivative A hA z hz (v j)
  rw [hv] at h
  change s.val (.inl q) ((Lq).symm (A.base ((Lp) ((Lp).symm z))))
      (fun j => (Lq).symm (fderiv ℝ A.base z (v j))) =
    A.transition ((Lp) ((Lp).symm z))
      (s.val (.inl p) ((Lp).symm z) (fun j => (Lp).symm (v j))) at h
  change s.val (.inl q) ((Lq).symm (A.base z))
      (fun j => (Lq).symm (fderiv ℝ A.base z (v j))) =
    A.transition z (s.val (.inl p) ((Lp).symm z) (fun j => (Lp).symm (v j)))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRetainedArrows
