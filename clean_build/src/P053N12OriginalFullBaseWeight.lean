import KnotHolonomy.ContractRevision20261020.PositiveWeights
import KnotHolonomy.P002I02.OriginalNativeArrows
import KnotHolonomy.P002I02.OriginalRegularCoefficients
import I13OriginalWeightReadback
/-! The original positive end weight descends through the unchanged complete
original native atlas, including the singular axis. No native weight supplier
is assumed: normal and regular chart values are proved to agree above the
same physical point before the global value is chosen. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def normalLift (s : Completion.Surface d) : Model 4 → ℝ :=
  Classical.choose (hphi.2 s)

theorem normalLift_smooth (s : Completion.Surface d) :
    ContDiffOn ℝ ∞ (normalLift S hphi s)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  (Classical.choose_spec (hphi.2 s)).1

theorem normalLift_readback (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    normalLift S hphi s z.val =
      S.weight (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) :=
  (Classical.choose_spec (hphi.2 s)).2.1 z

theorem normalLift_positive (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    0 < normalLift S hphi s z :=
  (Classical.choose_spec (hphi.2 s)).2.2.2 z hz

/-- Actual normal-overlap agreement extends through the axis by the retained
original density theorem. -/
theorem normalLift_overlap (s t : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts s) (S.atlas.charts t)) :
    EqOn (fun z => normalLift S hphi t (F.change z)) (normalLift S hphi s)
      F.change.source := by
  apply originalOverlapSource_eqOn_of_offAxis S.bundle (S.atlas.charts s)
    (S.atlas.charts t) F
  · exact (normalLift_smooth S hphi t).continuousOn.comp F.change.continuousOn
      (fun _ hz => F.target_subset (F.change.map_source hz))
  · exact (normalLift_smooth S hphi s).continuousOn.mono F.source_subset
  · intro z hz
    have htz : F.change z ∈
        ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts t).chart := by
      refine ⟨F.target_subset (F.change.map_source hz.1), ?_⟩
      rw [F.base_agreement z hz.1]
      exact hz.2.2
    exact (normalLift_readback S hphi t ⟨F.change z, htz⟩).trans
      ((congrArg S.weight (Subtype.ext (F.base_agreement z hz.1))).trans
        (normalLift_readback S hphi s ⟨z, hz.2⟩).symm)

theorem normalLift_sameBase (s t : Completion.Surface d) (z v : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hv : v ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts t).chart)
    (hp : ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart z =
      ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts t).chart v) :
    normalLift S hphi s z = normalLift S hphi t v := by
  obtain ⟨F, hzF, hF⟩ := S.atlas.overlap s t z v hz hv hp
  simpa only [hF] using (normalLift_overlap S hphi s t F hzF).symm

def chartLift : OriginalNativeChart S → Model 4 → ℝ
  | .inl s => normalLift S hphi s
  | .inr a => fun z => S.weight (originalRegularPoint S a z)

theorem chartLift_positive (i : OriginalNativeChart S) (z : Model 4)
    (hz : z ∈ originalNativeDomain S i) : 0 < chartLift S hphi i z := by
  cases i with
  | inl s => exact normalLift_positive S hphi s z hz
  | inr a => exact (hphi.1.2.1 (originalRegularPoint S a z)).1

theorem chartLift_smooth (i : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (chartLift S hphi i) (originalNativeDomain S i) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  cases i with
  | inl s => exact normalLift_smooth S hphi s
  | inr a =>
      exact (hphi.1.1.comp_contMDiffOn (originalRegularPoint_smoothOn S a)).contDiffOn

theorem normalLift_regular_sameBase (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) (z v : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hp : ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart z =
      originalRegularProjection S a v) :
    normalLift S hphi s z = S.weight (originalRegularPoint S a v) := by
  have hza : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu
      (S.atlas.charts s).chart := by
    refine ⟨hz, ?_⟩
    rw [hp]
    exact (originalRegularPoint S a v).property
  rw [normalLift_readback S hphi s ⟨z, hza⟩]
  congr 1
  exact Subtype.ext hp

/-- All full native chart lifts agree above the same actual base point. -/
theorem chartLift_sameBase (i j : OriginalNativeChart S) (z v : Model 4)
    (hz : z ∈ originalNativeDomain S i) (hv : v ∈ originalNativeDomain S j)
    (hp : originalNativeProjection S i z = originalNativeProjection S j v) :
    chartLift S hphi i z = chartLift S hphi j v := by
  cases i with
  | inl s =>
      cases j with
      | inl t => exact normalLift_sameBase S hphi s t z v hz hv hp
      | inr a => exact normalLift_regular_sameBase S hphi s a z v hz hp
  | inr a =>
      cases j with
      | inl t => exact (normalLift_regular_sameBase S hphi t a v z hv hp.symm).symm
      | inr b =>
          exact congrArg S.weight (Subtype.ext hp)

def originalWeightValue (q : Completion.Ambient d) : ℝ :=
  chartLift S hphi (Classical.choose (originalNativeCharts_cover S q))
    (Classical.choose (Classical.choose_spec (originalNativeCharts_cover S q)))

theorem originalWeightValue_positive (q : Completion.Ambient d) :
    0 < originalWeightValue S hphi q :=
  chartLift_positive S hphi _ _
    (Classical.choose_spec (Classical.choose_spec (originalNativeCharts_cover S q))).1

theorem originalWeightValue_projection (i : OriginalNativeChart S) (z : Model 4)
    (hz : z ∈ originalNativeDomain S i) :
    originalWeightValue S hphi (originalNativeProjection S i z) = chartLift S hphi i z := by
  unfold originalWeightValue
  exact chartLift_sameBase S hphi _ i _ z
    (Classical.choose_spec (Classical.choose_spec
      (originalNativeCharts_cover S (originalNativeProjection S i z)))).1 hz
    (Classical.choose_spec (Classical.choose_spec
      (originalNativeCharts_cover S (originalNativeProjection S i z)))).2

/-- The required global native supplier comes from the original regular end
weight condition; it retains every full normal chart value. -/
def originalBaseWeight : NativePositiveWeights.BaseWeight (originalNativeAtlas S) where
  val := originalWeightValue S hphi
  pos := originalWeightValue_positive S hphi
  smooth i := by
    apply (chartLift_smooth S hphi i).congr
    intro z hz
    exact originalWeightValue_projection S hphi i z hz

theorem originalBaseWeight_normal (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (originalBaseWeight S hphi).val
      (ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart z) =
      normalLift S hphi s z :=
  originalWeightValue_projection S hphi (.inl s) z hz

/-- Exact physical readback to the unchanged original input `S.weight`. -/
theorem originalBaseWeight_readback (q : ASDGeometry.Complement S.completion) :
    (originalBaseWeight S hphi).val q.val = S.weight q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  change originalWeightValue S hphi q.val = S.weight q
  have h := originalWeightValue_projection S hphi (.inr q) ((chartAt (Model 4) q) q)
    (originalRegularDomain_self S q)
  change originalWeightValue S hphi
      (originalRegularProjection S q ((chartAt (Model 4) q) q)) =
    S.weight (originalRegularPoint S q ((chartAt (Model 4) q) q)) at h
  simpa only [originalRegularProjection_self, originalRegularPoint_self] using h

#print axioms normalLift_overlap
#print axioms chartLift_sameBase
#print axioms originalBaseWeight
#print axioms originalBaseWeight_readback

end KnotHolonomy.P043OriginalWeight
