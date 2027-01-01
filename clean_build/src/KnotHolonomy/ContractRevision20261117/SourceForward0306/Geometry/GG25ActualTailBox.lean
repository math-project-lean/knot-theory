import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25FilledNativeBox
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25CommonBaseConstruction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
abbrev axisPlane := LinearMap.ker (normalProjection : Model 4 →L[ℝ] E2).toLinearMap
def axisBoxJoin (q : axisPlane × E2) : Model 4 := q.1.val + normalInclusion q.2
theorem join_normproj (q : axisPlane × E2) : normalProjection (axisBoxJoin q)=q.2 := by
  have hz : normalProjection q.1.val=0 := q.1.property
  simp only [axisBoxJoin,map_add,hz,zero_add,original_normalProjection_inclusion]
theorem join_cov (q : axisPlane × E2) :
    N (axisBoxJoin q) = axisBoxJoin (q.1,coverMap n q.2) := by
  have hz : normalProjection q.1.val=0 := q.1.property
  have ht := original_native_decomposition q.1.val
  rw [hz,map_zero,add_zero] at ht
  simp only [normalUniformizingCoordinates,join_normproj,axisBoxJoin,map_add,ht,
    original_tangentialProjection_normalInclusion,add_zero,hz,original_normalProjection_inclusion,zero_add]

theorem exists_actualTailBoxChart (a b : Model 4)
    (ha : a∈actualStrictTail S p₁) (hb : b∈actualStrictTail S p₂)
    (ha0 : normalProjection a=0) (hb0 : normalProjection b=0) (hq : F₁ a=F₂ b) :
    ∃ R : ℝ, ∃ hR : 0<R,
      ∃ H : C(Metric.ball (⟨a,ha0⟩ : axisPlane) R × fullDisk R,Model 4),
      ∀ q, let y := axisBoxJoin (q.1.val,q.2.val)
           H q = (C₂).chart.symm ((C₁).chart y) ∧
           y ∈ (C₁).chart.source ∧ H q ∈ (C₂).chart.source ∧
           (C₂).chart (H q)=(C₁).chart y ∧
           1 < actualAttachedTime d.disk ((C₁).chart y) ∧
           (normalProjection (H q)=0 ↔ q.2.val=0) ∧ ‖normalProjection (H q)‖<1 := by
  let A : axisPlane := ⟨a,ha0⟩
  let X := axisBoxJoin
  let y₀ : axisPlane × E2 := (A,0)
  have x0 : X y₀=a := by simp [X,y₀,axisBoxJoin,A]
  have cX : Continuous X := by exact (continuous_subtype_val.comp continuous_fst).add (normalInclusion.continuous.comp continuous_snd)
  have ea := normalUniformizingCoordinates_eq_self_of_axis n a ha0
  have eb := normalUniformizingCoordinates_eq_self_of_axis n b hb0
  have asrc : a∈(C₁).chart.source := ea ▸ ha.1
  have bsrc : b∈(C₂).chart.source := eb ▸ hb.1
  have eq : (C₁).chart a=(C₂).chart b := by
    change (C₁).chart (N a)=(C₂).chart (N b) at hq
    simpa only [ea,eb] using hq
  let K := fun q => (C₁).chart (X q)
  let Y := fun q => (C₂).chart.symm (K q)
  have ck (q) (hq : X q∈(C₁).chart.source) : ContinuousAt K q :=
    ((C₁).chart.continuousOn.continuousAt ((C₁).chart.open_source.mem_nhds hq)).comp cX.continuousAt
  have cy (q) (h1 : X q∈(C₁).chart.source) (h2 : K q∈(C₂).chart.target) : ContinuousAt Y q :=
    ((C₂).chart.symm.continuousOn.continuousAt ((C₂).chart.open_target.mem_nhds h2)).comp (ck q h1)
  have k0 : K y₀=(C₂).chart b := by simpa only [K,x0] using eq
  have y0 : Y y₀=b := by simp only [Y,k0,(C₂).chart.left_inv bsrc]
  have s0 : X y₀∈(C₁).chart.source := x0 ▸ asrc
  have t0 : K y₀∈(C₂).chart.target := k0 ▸ (C₂).chart.map_source bsrc
  have htime : 1<actualAttachedTime d.disk (K y₀) := by
    have hh := ha.2
    change 1<actualAttachedTime d.disk ((C₁).chart (N a)) at hh
    simpa only [K,x0,ea] using hh
  have hsmall : ‖normalProjection (Y y₀)‖ < 1 := by simp [y0,hb0]
  have H : ∀ᶠ q in 𝓝 y₀, X q∈(C₁).chart.source ∧ K q∈(C₂).chart.target ∧
      1<actualAttachedTime d.disk (K q) ∧ ‖normalProjection (Y q)‖<1 := by
    filter_upwards [cX.continuousAt.preimage_mem_nhds ((C₁).chart.open_source.mem_nhds s0),
      (ck y₀ s0).preimage_mem_nhds ((C₂).chart.open_target.mem_nhds t0),
      ((actualAttachedTime_continuous d.disk).continuousAt.comp (ck y₀ s0)).eventually (Ioi_mem_nhds htime),
      ((normalProjection.continuous.continuousAt.comp (cy y₀ s0 t0)).norm).eventually (Iio_mem_nhds hsmall)]
      with q h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨R,hR,hbox⟩ := Metric.mem_nhds_iff.mp H
  let B := Metric.ball A R
  let J (q : B × fullDisk R) : axisPlane × E2 := (q.1.val,q.2.val)
  have cj : Continuous J := by dsimp [J]; fun_prop
  have hqbox (q : B × fullDisk R) := hbox (a:=J q) (by
    change dist (J q) y₀ < R
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨q.1.property,by simpa [J,y₀] using q.2.property⟩)
  refine ⟨R,hR,⟨Y ∘ J, continuous_iff_continuousAt.mpr (fun q =>
    (cy _ (hqbox q).1 (hqbox q).2.1).comp cj.continuousAt)⟩,?_⟩
  intro q
  obtain ⟨hs,ht,hτ,hν⟩ := hqbox q
  have hsy := (C₂).chart.map_target ht
  have he := (C₂).chart.right_inv ht
  refine ⟨rfl,hs,hsy,he,hτ,?_,hν⟩
  change normalProjection (Y (J q))=0 ↔ _
  rw [normalProjection_eq_zero_iff,←(C₂).surface_iff _ hsy]
  change (C₂).chart ((C₂).chart.symm _) ∈ _ ↔ _
  rw [he,(C₁).surface_iff _ hs,←normalProjection_eq_zero_iff]
  rw [show normalProjection (X (J q))=q.2.val from join_normproj _]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_actualTailBoxChart
