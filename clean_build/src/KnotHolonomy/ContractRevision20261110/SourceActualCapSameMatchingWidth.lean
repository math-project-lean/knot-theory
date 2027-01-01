import KnotHolonomy.ContractRevision20261109.SourceActualCapSphereCollar
import KnotHolonomy.ContractRevision20261109.SourceActualCapUniformInjectivity

/-! Compactness supplies a positive UNIFORM closed sphere collar inside
one already selected original matching V. V and the actual SOURCE flow
remain fixed; the width is strictly below half the original flow width.
This permits a subsequent actual attachment to use a matching overlap. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualCapSameMatchingWidth
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapSphereCoordinates SourceActualCapSphereCollar
open SourceActualCapUniformInjectivity

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem exists_sameV_uniform_closed_collar_width
    (V : TopologicalSpace.Opens ClosedBall4)
    (hV : ∀ y : ClosedBall4,‖y.val‖=1 → y∈V) :
    ∃ β : ℝ,0<β ∧ β<capFlowWidth x d/2 ∧
      ∀ p : S3,∀ s : ℝ,0≤s → s≤β →
        capSphereTimeMap x d (p,s)∈(Subtype.val : ClosedBall4 → E4) '' (V : Set ClosedBall4) := by
  let Bad : Set E4 := (Subtype.val : ClosedBall4 → E4) '' ((V : Set ClosedBall4)ᶜ)
  have hBad : IsClosed Bad :=
    (V.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  let Good : Set (S3 × ℝ) := capSphereTimeMap x d ⁻¹' Badᶜ
  have hGood : IsOpen Good :=
    hBad.isOpen_compl.preimage (capSphereTimeMap_contMDiff x d).continuous
  have hzero : ∀ p : S3,(p,0)∈Good := by
    intro p
    change (actualCapSphereFlowData x d).flow p.val 0∉Bad
    rw [(actualCapSphereFlowData x d).zero]
    rintro ⟨y,hy,hyp⟩
    apply hy
    apply hV
    rw [hyp]
    simpa only [mem_sphere,dist_zero_right] using p.property
  obtain ⟨r,hr,hstrip⟩ := compact_base_uniform_closed_radius Good hGood hzero
  let β : ℝ := min (r/2) (capFlowWidth x d/4)
  have hw := (actualCapSphereFlowData x d).width_pos
  have hβ : 0<β := lt_min (half_pos hr) (div_pos hw (by norm_num))
  have hβhalf : β<capFlowWidth x d/2 :=
    (min_le_right _ _).trans_lt (by linarith)
  refine ⟨β,hβ,hβhalf,?_⟩
  intro p s hs0 hsβ
  have hsr : ‖s‖≤r := by
    rw [Real.norm_eq_abs,abs_of_nonneg hs0]
    exact (hsβ.trans (min_le_left _ _)).trans (half_le_self hr.le)
  have hnot := hstrip p s hsr
  have hdomain : (p,s)∈capSphereTimeDomain x d := by
    exact ⟨by change -capFlowWidth x d<s;linarith,
      hsβ.trans_lt (hβhalf.trans (half_lt_self hw))⟩
  have hb : capSphereTimeMap x d (p,s)∈closedBall (0:E4) 1 :=
    (capSphereTimeMap_closedBall_iff x d (p,s) hdomain).mpr hs0
  let y : ClosedBall4 := ⟨capSphereTimeMap x d (p,s),hb⟩
  refine ⟨y,?_,rfl⟩
  by_contra hy
  exact hnot ⟨y,hy,rfl⟩

#print axioms exists_sameV_uniform_closed_collar_width
end KnotHolonomy.ContractRevision20261110.SourceActualCapSameMatchingWidth
