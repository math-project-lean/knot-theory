import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25AxisContinuousBase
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

theorem actualStrictTail_axis_fibre_unique (p : Completion.Surface d.disk) (z w : Model 4)
    (hz : z∈actualStrictTail S p) (hw : w∈actualStrictTail S p)
    (hz0 : normalProjection z=0) (hw0 : normalProjection w=0)
    (he : uniformizingMap S.completion n (S.atlas.charts p).chart z =
      uniformizingMap S.completion n (S.atlas.charts p).chart w) : z=w := by
  have H := (S.atlas.charts p).chart.chart.injOn hz.1 hw.1 he
  simpa only [normalUniformizingCoordinates_eq_self_of_axis n z hz0,
    normalUniformizingCoordinates_eq_self_of_axis n w hw0] using H

theorem exists_actualAxialInverseGerms (hn : 0<n) (a b : Model 4)
    (ha : a∈actualStrictTail S p₁) (hb : b∈actualStrictTail S p₂)
    (ha0 : normalProjection a=0) (hb0 : normalProjection b=0) (hq : F₁ a=F₂ b) :
    ∃ g f : Model 4 → Model 4, g a=b ∧ f b=a ∧ ContinuousAt g a ∧ ContinuousAt f b ∧
      (∀ᶠ w in 𝓝 a, normalProjection w=0 → f (g w)=w) ∧
      (∀ᶠ w in 𝓝 b, normalProjection w=0 → g (f w)=w) := by
  obtain ⟨g,hg,cg,eg⟩ := exists_actualAxisContinuousBaseReadback x d S p₁ p₂ hn a b ha hb hb0 hq
  obtain ⟨f,hf,cf,ef⟩ := exists_actualAxisContinuousBaseReadback x d S p₂ p₁ hn b a hb ha ha0 hq.symm
  refine ⟨g,f,hg,hf,cg,cf,?_,?_⟩
  · have ef' := (hg ▸ cg : Tendsto g (𝓝 a) (𝓝 b)).eventually ef
    filter_upwards [eg,ef',(actualStrictTail_open S p₁).mem_nhds ha] with w h₁ h₂ hw
    intro hz
    exact actualStrictTail_axis_fibre_unique x d S p₁ _ _ h₂.1 hw
      (h₂.2.2.mpr (h₁.2.2.mpr hz)) hz (h₂.2.1.trans h₁.2.1)
  · have eg' := (hf ▸ cf : Tendsto f (𝓝 b) (𝓝 a)).eventually eg
    filter_upwards [ef,eg',(actualStrictTail_open S p₂).mem_nhds hb] with w h₁ h₂ hw
    intro hz
    exact actualStrictTail_axis_fibre_unique x d S p₂ _ _ h₂.1 hw
      (h₂.2.2.mpr (h₁.2.2.mpr hz)) hz (h₂.2.1.trans h₁.2.1)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_actualAxialInverseGerms
