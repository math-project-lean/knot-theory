import P053N12CompactWeightValue
import P053N12CompactWeightRetained
import P053N12CompactWeightCover
import P053N12CompactWeightCapCharts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Smoothness of the actual logarithmic blend. Each zero extension is
proved locally: its support lies in its original open piece, where it is a
product of genuine native smooth scalars. Outside that support it is locally
zero. The original finite chart-lift theorem then gives the unchanged same-Q
atlas. No smoothness of either coarse branched projection is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P043OriginalWeight
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983
open Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open GG39bOriginalNative GG39bOriginalNativeLaws

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

theorem retainedCopiedValue_positive (p : ActualTwoCapAttachment x d S.completion) :
    0<retainedCopiedValue x d n S hphi p := by
  classical
  by_cases h : ∃q : capAttachmentOriginalPiece x d S.completion,
      rightInclusion (actualTwoCapOverlap x d S.completion) q=p
  · obtain ⟨q,rfl⟩ := h
    rw [retainedCopiedValue_right]
    exact (originalBaseWeight S hphi).pos _
  · rw [retainedCopiedValue,Function.extend_apply' _ _ p h]
    norm_num

theorem retained_projection_range (β : ℝ) (j : Normalized809Index x d n S)
    (hj : ∃r,j=Sum.inr (Sum.inr r)) (z : E4)
    (hz : z∈(normalized809Family x d n S hn β j).domain) :
    (normalized809Family x d n S hn β j).projection z∈range (copy x d n S) := by
  obtain ⟨r,rfl⟩ := hj
  cases r with
  | inl p =>
      obtain ⟨h,hp,_,_⟩ := retained996_readback x d n S hn β p.1 p.2 z hz
      exact ⟨⟨uniformizingMap S.completion n (S.atlas.charts p.1).chart
        ((retained950NativeGauge (retained984Weight x d n S p.1 p.2.val)).symm z),h.2⟩,hp.symm⟩
  | inr q =>
      obtain ⟨_,r,_,hp⟩ := retained949_ordinary_parameter_readback x d n S q.1
        ((retained950NativeGauge (retained809OrdinaryWeight x d n S q.1 q.2.val)).symm z) hz.1
      exact ⟨r,hp.symm⟩

theorem retainedLogTerm_chart (j : Normalized809Index x d n S)
    (hj : ∃r,j=Sum.inr (Sum.inr r)) (z : E4)
    (hz : z∈(normalized809Family x d n S hn B.D.charts.beta j).domain) :
    retainedLogTerm x d n S hn anchor B hphi
      ((normalized809Family x d n S hn B.D.charts.beta j).projection z)=
      (compactCutoff x d n S hn anchor B).scalar
        ((normalized809Family x d n S hn B.D.charts.beta j).projection z)*
      Real.log (retainedCopiedValue x d n S hphi
        ((normalized809Family x d n S hn B.D.charts.beta j).projection z)) := by
  obtain ⟨q,hq⟩ := retained_projection_range x d n S hn B.D.charts.beta j hj z hz
  rw [←hq,retainedLogTerm_right]
  have hw : retainedCopiedValue x d n S hphi (copy x d n S q) =
      (originalBaseWeight S hphi).val q.val := retainedCopiedValue_right x d n S hphi q
  rw [hw]

theorem retainedLogTerm_smooth :
    ∀i,ContDiffOn ℝ ∞ (retainedLogTerm x d n S hn anchor B hphi ∘ B.D.native.projection i)
      (B.D.native.domain i) := by
  classical
  intro i z hz
  by_cases hp : B.D.native.projection i z∈tsupport (compactCutoff x d n S hn anchor B).scalar
  · obtain ⟨j,y,hj,hy,he⟩ := cutoff_support_retained_cover x d n S hn anchor B _ hp
    have ht := (cutoff_all_native_smooth x d n S hn anchor B (compactLevels x d n S hn anchor B) j).contDiffAt
      ((normalized809Family x d n S hn B.D.charts.beta j).domain_open.mem_nhds hy)
    have hw := (retainedCopiedValue_smooth x d n S hn hphi B.D.charts.beta j hj).contDiffAt
      ((normalized809Family x d n S hn B.D.charts.beta j).domain_open.mem_nhds hy)
    have hs : ContDiffAt ℝ ∞
        (retainedLogTerm x d n S hn anchor B hphi ∘
          (normalized809Family x d n S hn B.D.charts.beta j).projection) y := by
      apply (ht.mul (hw.log (retainedCopiedValue_positive x d n S hphi _).ne')).congr_of_eventuallyEq
      filter_upwards [(normalized809Family x d n S hn B.D.charts.beta j).domain_open.mem_nhds hy]
        with v hv
      exact retainedLogTerm_chart x d n S hn anchor B hphi j hj v hv
    exact (smoothAt_of_normalized_chart x d n S hn anchor B _ j i y z hy hz he hs).contDiffWithinAt
  · have he := ((B.D.native.projection_continuous i).continuousAt
        ((B.D.native.domain_open i).mem_nhds hz)).eventually (notMem_tsupport_iff_eventuallyEq.mp hp)
    have hs : ContDiffAt ℝ ∞ (retainedLogTerm x d n S hn anchor B hphi ∘ B.D.native.projection i) z := by
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E4 => (0:ℝ)) z).congr_of_eventuallyEq
      filter_upwards [he] with v hv
      exact retainedLogTerm_zero x d n S hn anchor B hphi _ hv
    exact hs.contDiffWithinAt

variable [NeZero n] (hS : S.GeometryConditions) (rates mu : Bool → ℝ)

theorem capCopiedValue_positive (p : ActualTwoCapAttachment x d S.completion) :
    0<capCopiedValue x d n hn S hS anchor B rates mu p := by
  classical
  by_cases h : ∃q : actualTwoCapPieces x d,
      leftInclusion (actualTwoCapOverlap x d S.completion) q=p
  · obtain ⟨q,rfl⟩ := h
    rw [capCopiedValue_left]
    exact coarseCapValue_positive x d n hn S hS anchor B rates mu q
  · rw [capCopiedValue,Function.extend_apply' _ _ p h]
    norm_num

theorem capLogTerm_chart (j : Normalized809Index x d n S)
    (hj : ∀r,j≠Sum.inr (Sum.inr r)) (z : E4)
    (hz : z∈(normalized809Family x d n S hn B.D.charts.beta j).domain) :
    capLogTerm x d n S hn anchor B (coarseCapValue x d n hn S hS anchor B rates mu)
      ((normalized809Family x d n S hn B.D.charts.beta j).projection z)=
      (1-(compactCutoff x d n S hn anchor B).scalar
        ((normalized809Family x d n S hn B.D.charts.beta j).projection z))*
      Real.log (capCopiedValue x d n hn S hS anchor B rates mu
        ((normalized809Family x d n S hn B.D.charts.beta j).projection z)) := by
  obtain ⟨q,hq⟩ := cap_projection_range x d n hn S B.D.charts.beta j hj z hz
  rw [←hq,capLogTerm_left,capCopiedValue_left]

theorem capLogTerm_smooth :
    ∀i,ContDiffOn ℝ ∞
      (capLogTerm x d n S hn anchor B (coarseCapValue x d n hn S hS anchor B rates mu) ∘
        B.D.native.projection i) (B.D.native.domain i) := by
  classical
  intro i z hz
  by_cases hp : B.D.native.projection i z∈
      tsupport (fun p => 1-(compactCutoff x d n S hn anchor B).scalar p)
  · obtain ⟨q,hq⟩ := complementCutoff_support_in_cap x d n S hn anchor B _ hp
    obtain ⟨j,y,hj,hy,he⟩ := cap_normalized_cover x d n hn S q B.D.charts.beta
    have ht := (cutoff_all_native_smooth x d n S hn anchor B (compactLevels x d n S hn anchor B) j).contDiffAt
      ((normalized809Family x d n S hn B.D.charts.beta j).domain_open.mem_nhds hy)
    have hw := (capCopiedValue_smooth x d n hn S hS anchor B rates mu B.D.charts.beta j hj).contDiffAt
      ((normalized809Family x d n S hn B.D.charts.beta j).domain_open.mem_nhds hy)
    have hs : ContDiffAt ℝ ∞
        (capLogTerm x d n S hn anchor B (coarseCapValue x d n hn S hS anchor B rates mu) ∘
          (normalized809Family x d n S hn B.D.charts.beta j).projection) y := by
      apply ((contDiffAt_const.sub ht).mul
        (hw.log (capCopiedValue_positive x d n S hn anchor B hS rates mu _).ne')).congr_of_eventuallyEq
      filter_upwards [(normalized809Family x d n S hn B.D.charts.beta j).domain_open.mem_nhds hy]
        with v hv
      exact capLogTerm_chart x d n S hn anchor B hS rates mu j hj v hv
    exact (smoothAt_of_normalized_chart x d n S hn anchor B _ j i y z hy hz (he.trans hq) hs).contDiffWithinAt
  · have he := ((B.D.native.projection_continuous i).continuousAt
        ((B.D.native.domain_open i).mem_nhds hz)).eventually (notMem_tsupport_iff_eventuallyEq.mp hp)
    have hs : ContDiffAt ℝ ∞
        (capLogTerm x d n S hn anchor B (coarseCapValue x d n hn S hS anchor B rates mu) ∘
          B.D.native.projection i) z := by
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E4 => (0:ℝ)) z).congr_of_eventuallyEq
      filter_upwards [he] with v hv
      apply capLogTerm_zero x d n S hn anchor B _ _
      change 1-(compactCutoff x d n S hn anchor B).scalar (B.D.native.projection i v)=0 at hv
      linarith
    exact hs.contDiffWithinAt

def value : ActualTwoCapAttachment x d S.completion → ℝ :=
  compactValue x d n S hn anchor B hphi (coarseCapValue x d n hn S hS anchor B rates mu)

theorem value_positive (p : ActualTwoCapAttachment x d S.completion) :
    0<value x d n S hn anchor B hphi hS rates mu p := compactValue_positive _ _ _ _ _ _ _ _ _ _

theorem value_smooth : ∀i,ContDiffOn ℝ ∞
    (value x d n S hn anchor B hphi hS rates mu ∘ B.D.native.projection i) (B.D.native.domain i) := by
  intro i
  exact Real.contDiff_exp.comp_contDiffOn
    ((retainedLogTerm_smooth x d n S hn anchor B hphi i).add
      (capLogTerm_smooth x d n S hn anchor B hS rates mu i))

def weight : NativePositiveWeights.BaseWeight B.D.native where
  val := value x d n S hn anchor B hphi hS rates mu
  pos := value_positive x d n S hn anchor B hphi hS rates mu
  smooth := value_smooth x d n S hn anchor B hphi hS rates mu


#print axioms retainedLogTerm_smooth
#print axioms capLogTerm_smooth
#print axioms weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
