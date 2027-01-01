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
theorem native_section_continuous_at_axis (n : ℕ) (R : Model 4 → Model 4)
    (hR : RightInverse R (normalUniformizingCoordinates n))
    (z : Model 4) (hz : normalProjection z=0) :
    R z=z ∧ ContinuousAt R z := by
  have hproj (y) : coverMap n (normalProjection (R y))=normalProjection y := by
    rw [←normalProjection_normalUniformizingCoordinates,hR]
  have hnorm (y) : ‖normalProjection (R y)‖=‖normalProjection y‖ := by
    rw [←coverMap_norm n (normalProjection (R y)),hproj]
  have htan (y) : tangentialProjection (R y)=y-normalInclusion (normalProjection y) := by
    have h := hR y
    change tangentialProjection (R y)+normalInclusion (coverMap n (normalProjection (R y)))=y at h
    rw [hproj] at h
    exact (eq_sub_iff_add_eq).mpr h
  have hcz : normalProjection (R z)=0 := norm_eq_zero.mp (by rw [hnorm,hz,norm_zero])
  have hrz : R z=z := by
    rw [←original_native_decomposition (R z),htan,hz,hcz,map_zero,sub_zero,add_zero]
  refine ⟨hrz,?_⟩
  have hlim : Tendsto (fun y=>normalProjection (R y)) (𝓝 z) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [hnorm,hz,norm_zero] using normalProjection.continuous.continuousAt.norm (a:=z) |>.tendsto
  have he : R = fun y => (y-normalInclusion (normalProjection y))+normalInclusion (normalProjection (R y)) := by
    funext y; rw [←htan,original_native_decomposition]
  change Tendsto R _ _
  rw [hrz,he]
  simpa only [Pi.sub_apply,Function.comp_apply,id_eq,hz,map_zero,sub_zero,add_zero] using
    ((continuous_id.sub (normalInclusion.continuous.comp normalProjection.continuous)).continuousAt (x:=z)).tendsto.add
      (normalInclusion.continuous.continuousAt.tendsto.comp hlim)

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

theorem exists_actualAxisContinuousBaseReadback (hn : 0<n) (a b : Model 4)
    (ha : a∈actualStrictTail S p₁) (hb : b∈actualStrictTail S p₂)
    (haxis : normalProjection b=0) (hq : F₁ a=F₂ b) :
    ∃ g : Model 4 → Model 4, g a=b ∧ ContinuousAt g a ∧
      ∀ᶠ w in 𝓝 a, g w∈actualStrictTail S p₂ ∧ F₂ (g w)=F₁ w ∧
        (normalProjection (g w)=0 ↔ normalProjection w=0) := by
  classical
  choose R hr using positiveNativeUniformizing_onto n hn
  have hsection := native_section_continuous_at_axis n R hr b haxis
  let Y := fun w => (C₂).chart.symm (F₁ w)
  have htarget : F₁ a∈(C₂).chart.target := hq ▸ (C₂).chart.map_source hb.1
  have hY : Y a=b := by
    dsimp only [Y]; rw [hq]; exact ((C₂).chart.left_inv hb.1).trans (normalUniformizingCoordinates_eq_self_of_axis n b haxis)
  have hF : ContinuousAt F₁ a :=
    ((C₁).chart.continuousOn.continuousAt ((C₁).chart.open_source.mem_nhds ha.1)).comp
      (normalUniformizingCoordinates_continuous n).continuousAt
  have hCY : ContinuousAt Y a :=
    ((C₂).chart.symm.continuousOn.continuousAt ((C₂).chart.open_target.mem_nhds htarget)).comp hF
  let g := R ∘ Y
  have hga : g a=b := by change R (Y a)=_; rw [hY,hsection.1]
  have hgc : ContinuousAt g a := (hY ▸ hsection.2).comp hCY
  refine ⟨g,hga,hgc,?_⟩
  have hG := hgc.preimage_mem_nhds ((actualStrictTail_open S p₂).mem_nhds (hga ▸ hb))
  have hT := hF.preimage_mem_nhds ((C₂).chart.open_target.mem_nhds htarget)
  filter_upwards [hG,hT,(actualStrictTail_open S p₁).mem_nhds ha] with w hw ht hw₁
  have hread : F₂ (g w)=F₁ w := by
    change (C₂).chart (N (R (Y w)))=_
    rw [hr]; exact (C₂).chart.right_inv ht
  refine ⟨hw,hread,?_⟩
  rw [←actualUniformizingMap_surface_iff S.completion n C₂ (g w) hw.1,
    hread,actualUniformizingMap_surface_iff S.completion n C₁ w hw₁.1]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_actualAxisContinuousBaseReadback
