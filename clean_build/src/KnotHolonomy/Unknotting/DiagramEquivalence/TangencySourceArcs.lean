import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyMoveLocalization
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleSourceArcs

/-!
# Actual Circle source arcs for a generic RII event

The raw RII source inverse is given jointly only at the origin. Actual inverse
function charts give smaller genuine open spacetime cores. The raw normal-form
target guards and inverse continuity identify these cores with the original
source inverses. Disjoint Circle charts then produce literal fixed-domain arcs.
-/

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencySourceArcs
open PlanarMovieJets GenericPlanarMovie TangencyBranchNormalForm TangencyMoveLocalization
open TripleBranchNormalForm TripleNormalForms TripleSourceArcs

/-- Global smoothness of the actual forward coordinate and only continuity of
its actual inverse at the origin suffice for a genuine small spacetime core.
The supplied actual target germ proves raw admissibility; no openness of the
full family of raw source fibers is assumed. -/
theorem exists_source_core_of_target_germ (S : ℝ → OpenPartialHomeomorph ℝ ℝ)
    (hS : ∀ t, ContDiffOn ℝ ∞ (S t) (S t).source ∧
      ContDiffOn ℝ ∞ (S t).symm (S t).target)
    (hf : ContDiff ℝ ∞ (fun p : Source => S p.1 p.2))
    (h0 : (0 : ℝ) ∈ (S 0).source) (hz : S 0 0 = 0)
    (hi : ContinuousAt (fun p : Source => (S p.1).symm p.2) (0,0))
    (htarget : ∀ᶠ p : Source in 𝓝 (0,0), p.2 ∈ (S p.1).target) :
    ∃ e : OpenPartialHomeomorph Source Source,
      (∀ p, e p = (p.1,S p.1 p.2)) ∧ (0,0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, p.2 ∈ (S p.1).source) ∧
      ∀ q ∈ e.target, q.2 ∈ (S q.1).target ∧
        e.symm q = (q.1,(S q.1).symm q.2) := by
  let g : Source → ℝ := fun p => S p.1 p.2
  have hd := source_coordinate_deriv_ne_zero (S 0) (hS 0).1 (hS 0).2 h0 hz
  have hs : HasDerivAt (S 0) (deriv (S 0) 0) 0 :=
    (((hS 0).1 0 h0).contDiffAt ((S 0).open_source.mem_nhds h0)).differentiableAt
      (by simp) |>.hasDerivAt
  have hgd : HasDerivAt (fun u : ℝ => g (0,u)) (fderiv ℝ g (0,0) (0,1)) 0 :=
    (hf.differentiable (by simp) (0,0)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0))
  have hdx : fderiv ℝ g (0,0) (0,1) ≠ 0 := by
    rw [hgd.unique hs]
    exact hd
  obtain ⟨e₀,he₀,he₀0,he₀s,he₀i⟩ := exists_spaceLevel_chart hf hdx
  have hiz : (S 0).symm 0 = 0 := by
    simpa only [hz] using (S 0).left_inv h0
  have hInv : ContinuousAt (fun q : Source => (q.1,(S q.1).symm q.2)) (0,0) :=
    continuousAt_fst.prodMk hi
  have hInvNear : ∀ᶠ q : Source in 𝓝 (0,0),
      (q.1,(S q.1).symm q.2) ∈ e₀.source := by
    have hit : Tendsto (fun q : Source => (q.1,(S q.1).symm q.2)) (𝓝 (0,0)) (𝓝 (0,0)) := by simpa only [hiz] using hInv.tendsto
    exact hit.eventually (e₀.open_source.mem_nhds he₀0)
  have hForward : Tendsto (fun p : Source => (p.1,S p.1 p.2))
      (𝓝 (0,0)) (𝓝 (0,0)) := by
    simpa only [hz] using (contDiff_fst.prodMk hf).continuous.tendsto ((0,0) : Source)
  have hrawNear : ∀ᶠ p : Source in 𝓝 (0,0), p.2 ∈ (S p.1).source := by
    filter_upwards [hForward.eventually htarget,hForward.eventually hInvNear,
      e₀.open_source.mem_nhds he₀0] with p hpTarget hpInverse hp
    have heq : e₀ (p.1,(S p.1).symm (S p.1 p.2)) = e₀ p := by
      rw [he₀,he₀]
      exact Prod.ext rfl ((S p.1).right_inv hpTarget)
    have hpoint := congrArg e₀.symm heq
    rw [e₀.left_inv hpInverse,e₀.left_inv hp] at hpoint
    have hsource := (S p.1).map_target hpTarget
    exact (congrArg Prod.snd hpoint) ▸ hsource
  let V : Set Source := interior {p | p.2 ∈ (S p.1).source}
  have hV0 : (0,0) ∈ V := mem_interior_iff_mem_nhds.mpr hrawNear
  let e := e₀.restrOpen V isOpen_interior
  have he : ∀ p, e p = (p.1,S p.1 p.2) := he₀
  have hraw : ∀ p ∈ e.source, p.2 ∈ (S p.1).source :=
    fun _ hp => interior_subset (s := {p : Source | p.2 ∈ (S p.1).source}) hp.2
  refine ⟨e,he,⟨he₀0,hV0⟩,he₀s.mono inter_subset_left,
    he₀i.mono inter_subset_left,hraw,?_⟩
  intro q hq
  have hp := e.map_target hq
  have htime : (e.symm q).1 = q.1 := inverse_preserves_time e (fun p => by rw [he]) hq
  have hguard : (e.symm q).2 ∈ (S q.1).source := htime ▸ hraw _ hp
  have hvalue : S q.1 (e.symm q).2 = q.2 := by
    have hv := congrArg Prod.snd (e.right_inv hq)
    simpa only [he,htime] using hv
  refine ⟨hvalue ▸ (S q.1).map_source hguard,Prod.ext htime ?_⟩
  exact ((S q.1).left_inv hguard).symm.trans (congrArg (S q.1).symm hvalue)

/-- The pair-valued ordinary RII normal model, before fixed cutoff insertion. -/
def rawModel (Rscale t : ℝ) (i : Fin 2) (u : ℝ) : Source :=
  if i = 0 then (u,0) else (u,u^2-t/Rscale)

/-- Construct genuinely jointly smooth restricted source families from the
actual raw RII coordinates. Every raw guard and inverse identity is proved
from the supplied normal form, rather than strengthening its inverse API. -/
theorem exists_normal_form_source_cores {γ₀ γ₁ : Source → Plane}
    (R : BranchNormalForm γ₀ γ₁) :
    ∃ S : Fin 2 → ℝ → OpenPartialHomeomorph ℝ ℝ,
      (∀ i, SmoothChartFamily (S i)) ∧ (∀ i, S i 0 0 = 0) ∧
      (∀ i t u, u ∈ (S i t).source →
        u ∈ (branchSource R i t).source ∧
        S i t u = R.commonSource (branchSource R i t u)) ∧
      (∀ i t u, u ∈ (S i t).target →
        R.commonSource.symm u ∈ (branchSource R i t).target ∧
        (S i t).symm u = (branchSource R i t).symm (R.commonSource.symm u)) ∧
      ∀ᶠ p : Source in 𝓝 (0,0), ∀ i,
        p.2 ∈ (S i p.1).source ∧ branchGerm γ₀ γ₁ i p ∈ (R.plane p.1).source ∧
        R.plane p.1 (branchGerm γ₀ γ₁ i p) = rawModel R.scale p.1 i (S i p.1 p.2) := by
  have hcore : ∀ i : Fin 2, ∃ e : OpenPartialHomeomorph Source Source,
      (∀ p, e p = (p.1,branchSource R i p.1 p.2)) ∧ (0,0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, p.2 ∈ (branchSource R i p.1).source) ∧
      ∀ q ∈ e.target, q.2 ∈ (branchSource R i q.1).target ∧
        e.symm q = (q.1,(branchSource R i q.1).symm q.2) := by
    intro i
    apply exists_source_core_of_target_germ (branchSource R i)
    · fin_cases i
      · exact R.source₀_smooth
      · exact R.source₁_smooth
    · fin_cases i
      · exact R.source₀_joint
      · exact R.source₁_joint
    · fin_cases i
      · exact R.source₀_origin
      · exact R.source₁_origin
    · fin_cases i
      · exact R.source₀_zero
      · exact R.source₁_zero
    · fin_cases i
      · exact R.source₀_inverse_joint.continuousAt
      · exact R.source₁_inverse_joint.continuousAt
    · filter_upwards [R.normal_form] with p hp
      fin_cases i
      · exact hp.2.1
      · exact hp.2.2.1
  choose e he he0 hes hei hraw hinv using hcore
  have htime : ∀ i p, (e i p).1 = p.1 := fun i p => by rw [he]
  let B : Fin 2 → ℝ → OpenPartialHomeomorph ℝ ℝ := fun i => sliceChart (e i) (htime i)
  let S : Fin 2 → ℝ → OpenPartialHomeomorph ℝ ℝ :=
    fun i t => (B i t).trans R.commonSource
  have hCommon : SmoothChartFamily (fun _ : ℝ => R.commonSource) := by
    refine ⟨fun _ => ⟨R.common_smooth,R.common_inverse_smooth⟩,?_,?_⟩
    · intro q hq
      exact ((R.common_smooth q.2 hq).contDiffAt (R.commonSource.open_source.mem_nhds hq)).comp q contDiffAt_snd
    · intro q hq
      exact ((R.common_inverse_smooth q.2 hq).contDiffAt (R.commonSource.open_target.mem_nhds hq)).comp q contDiffAt_snd
  have hS : ∀ i, SmoothChartFamily (S i) := fun i =>
    (smoothChartFamily_slice (e i) (htime i) (hes i) (hei i)).trans hCommon
  have hz : ∀ i : Fin 2, branchSource R i 0 0 = 0 := by
    intro i
    fin_cases i
    · exact R.source₀_zero
    · exact R.source₁_zero
  have hSzero : ∀ i, S i 0 0 = 0 := by
    intro i
    change R.commonSource ((e i (0,0)).2) = 0
    rw [he,hz]
    exact R.common_zero
  have hSraw : ∀ i t u, u ∈ (S i t).source →
      u ∈ (branchSource R i t).source ∧
      S i t u = R.commonSource (branchSource R i t u) := by
    intro i t u hu
    exact ⟨hraw i (t,u) hu.1,by change R.commonSource ((e i (t,u)).2) = _; rw [he]⟩
  have hSinv : ∀ i t u, u ∈ (S i t).target →
      R.commonSource.symm u ∈ (branchSource R i t).target ∧
      (S i t).symm u = (branchSource R i t).symm (R.commonSource.symm u) := by
    intro i t u hu
    obtain ⟨ht,hpair⟩ := hinv i (t,R.commonSource.symm u) hu.2
    exact ⟨ht,congrArg Prod.snd hpair⟩
  have hnear : ∀ i : Fin 2, ∀ᶠ p : Source in 𝓝 (0,0),
      p.2 ∈ (S i p.1).source ∧ branchGerm γ₀ γ₁ i p ∈ (R.plane p.1).source ∧
      R.plane p.1 (branchGerm γ₀ γ₁ i p) = rawModel R.scale p.1 i (S i p.1 p.2) := by
    intro i
    have hf : ContDiff ℝ ∞ (fun p : Source => branchSource R i p.1 p.2) := by
      fin_cases i
      · exact R.source₀_joint
      · exact R.source₁_joint
    have htend : Tendsto (fun p : Source => (p.1,branchSource R i p.1 p.2))
        (𝓝 (0,0)) (𝓝 (0,0)) := by
      simpa only [hz i] using (contDiff_fst.prodMk hf).continuous.tendsto ((0,0) : Source)
    filter_upwards [htend.eventually R.normal_form,(e i).open_source.mem_nhds (he0 i)] with p hp hpe
    have hg := hraw i p hpe
    have hleft : (branchSource R i p.1).symm (branchSource R i p.1 p.2) = p.2 :=
      (branchSource R i p.1).left_inv hg
    have hcommon : branchSource R i p.1 p.2 ∈ R.commonSource.source := hp.1
    have hsource : p.2 ∈ (S i p.1).source :=
      ⟨hpe,by change (e i p).2 ∈ R.commonSource.source; simpa only [he] using hcommon⟩
    refine ⟨hsource,?_,?_⟩
    · fin_cases i
      · change (R.source₀ p.1).symm (R.source₀ p.1 p.2) = p.2 at hleft
        simpa [branchSource,branchGerm,hleft] using hp.2.2.2.1
      · change (R.source₁ p.1).symm (R.source₁ p.1 p.2) = p.2 at hleft
        simpa [branchSource,branchGerm,hleft] using hp.2.2.2.2.1
    · rw [(hSraw i p.1 p.2 hsource).2]
      fin_cases i
      · change (R.source₀ p.1).symm (R.source₀ p.1 p.2) = p.2 at hleft
        simpa [branchSource,branchGerm,rawModel,hleft] using hp.2.2.2.2.2.1
      · change (R.source₁ p.1).symm (R.source₁ p.1 p.2) = p.2 at hleft
        simpa [branchSource,branchGerm,rawModel,hleft] using hp.2.2.2.2.2.2
  refine ⟨S,hS,hSzero,hSraw,hSinv,?_⟩
  filter_upwards [hnear 0,hnear 1] with p hp0 hp1
  intro i
  fin_cases i
  · exact hp0
  · exact hp1


/-- The actual RII normal form yields disjoint literal `(-10,10)` Circle arcs
throughout one time interval, with one positive source scale. Joint smoothness
comes from the constructed spacetime cores, not a promoted raw inverse API. -/
theorem normal_form_source_arcs_nearby {γ₀ γ₁ : Source → Plane}
    (R : BranchNormalForm γ₀ γ₁) (θ : Fin 2 → ℝ)
    (hθ : Injective (fun i => Circle.exp (θ i))) :
    ∃ ε > 0, ∃ r > 0,
      (∀ i, ContMDiffOn 𝓘(ℝ, Source) (𝓡 1) ∞
        (fun p : Source => Circle.exp
          (θ i + (branchSource R i p.1).symm (R.commonSource.symm (r*p.2))))
        (Ioo (-ε) ε ×ˢ Ioo (-10 : ℝ) 10)) ∧
      ∀ t : ℝ, |t| < ε → ∃ arcs : Fin 2 → Reidemeister.SourceArc,
        (∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target) ∧
        ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
          let u := (branchSource R i t).symm (R.commonSource.symm (r*s))
          (arcs i).chart s = Circle.exp (θ i+u) ∧
          R.commonSource.symm (r*s) ∈ (branchSource R i t).target ∧
          u ∈ (branchSource R i t).source ∧
          branchSource R i t u = R.commonSource.symm (r*s) ∧
          branchGerm γ₀ γ₁ i (t,u) ∈ (R.plane t).source ∧
          R.plane t (branchGerm γ₀ γ₁ i (t,u)) = rawModel R.scale t i (r*s) := by
  obtain ⟨S,hS,hSz,hraw,hinv,hevent⟩ := exists_normal_form_source_cores R
  obtain ⟨ε,hε,r,hr,hnear⟩ := exists_raw_source_arcs_nearby θ hθ S hS hSz
    (branchGerm γ₀ γ₁) R.plane (rawModel R.scale) hevent
  have htarget : ∀ i p, p ∈ Ioo (-ε) ε ×ˢ Ioo (-10 : ℝ) 10 →
      r*p.2 ∈ (S i p.1).target := by
    intro i p hp
    obtain ⟨arcs,_,harcs⟩ := hnear p.1 (abs_lt.mpr hp.1)
    exact (harcs i p.2 hp.2).2.1
  refine ⟨ε,hε,r,hr,?_,?_⟩
  · intro i
    have hsmooth := raw_inverse_arc_joint_smooth (θ i) r (S i) (hS i) _ (htarget i)
    apply hsmooth.congr
    intro p hp
    rw [(hinv i p.1 (r*p.2) (htarget i p hp)).2]
  · intro t ht
    obtain ⟨arcs,hdisj,harcs⟩ := hnear t ht
    refine ⟨arcs,hdisj,?_⟩
    intro i s hs
    obtain ⟨hchart,hTarget,_,_,hPlane,hModel⟩ := harcs i s hs
    obtain ⟨hRawTarget,hInverse⟩ := hinv i t (r*s) hTarget
    rw [hInverse] at hchart hPlane hModel
    exact ⟨hchart,hRawTarget,(branchSource R i t).map_target hRawTarget,
      (branchSource R i t).right_inv hRawTarget,hPlane,hModel⟩

/-- Actual generic RII movie data construct the source arcs and their actual
normal-form identities on the entire literal interval. No Circle source arc,
raw source product neighborhood, or model equality is assumed separately. -/
theorem generic_rii_source_arcs_nearby {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0) :
    ∃ R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1),
      ∃ ε > 0, ∃ r > 0,
        (∀ i, ContMDiffOn 𝓘(ℝ, Source) (𝓡 1) ∞
          (fun p : Source => Circle.exp
            (x.2 i + (branchSource R i p.1).symm (R.commonSource.symm (r*p.2))))
          (Ioo (-ε) ε ×ˢ Ioo (-10 : ℝ) 10)) ∧
        ∀ t : ℝ, |t| < ε → ∃ arcs : Fin 2 → Reidemeister.SourceArc,
          (∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target) ∧
          ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
            let u := (branchSource R i t).symm (R.commonSource.symm (r*s))
            (arcs i).chart s = Circle.exp (x.2 i+u) ∧
            R.commonSource.symm (r*s) ∈ (branchSource R i t).target ∧
            u ∈ (branchSource R i t).source ∧
            branchSource R i t u = R.commonSource.symm (r*s) ∧
            planeFamily H a (x.1+t) ((arcs i).chart s) - eventPoint H a x ∈ (R.plane t).source ∧
            R.plane t (planeFamily H a (x.1+t) ((arcs i).chart s) - eventPoint H a x) =
              rawModel R.scale t i (r*s) := by
  obtain ⟨R⟩ := normalForm_of_actual_rii_zero hH hg x hx hz
  obtain ⟨ε,hε,r,hr,hsmooth,hnear⟩ := normal_form_source_arcs_nearby R x.2 hx.2
  refine ⟨R,ε,hε,r,hr,hsmooth,?_⟩
  intro t ht
  obtain ⟨arcs,hdisj,harcs⟩ := hnear t ht
  refine ⟨arcs,hdisj,?_⟩
  intro i s hs
  obtain ⟨hchart,hTarget,hSource,hCoord,hPlane,hModel⟩ := harcs i s hs
  have hactual : branchGerm (localBranch H a x 0) (localBranch H a x 1) i
      (t,(branchSource R i t).symm (R.commonSource.symm (r*s))) =
      planeFamily H a (x.1+t) ((arcs i).chart s) - eventPoint H a x := by
    rw [hchart]
    fin_cases i <;> rfl
  exact ⟨hchart,hTarget,hSource,hCoord,hactual ▸ hPlane,hactual ▸ hModel⟩
end KnotHolonomy.Unknotting.DiagramEquivalence.TangencySourceArcs