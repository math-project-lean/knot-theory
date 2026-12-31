import KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalEmbeddedSurfaceHasAnInjectiveOpenLift

section Branches

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Both branches are genuine inverses of the same function. On the common
-- domain their equalizer is exactly the set where the second inverse
-- takes values in the first source. This also proves openness at every
-- point of the equalizer without any global continuity assumption on F.
private theorem inverse_equal_iff_mem
    (F : X → Y) (e f : OpenPartialHomeomorph X Y)
    (he : F = ⇑e) (hf : F = ⇑f)
    (y : Y) (hy : y ∈ e.target) (hy' : y ∈ f.target) :
    e.symm y = f.symm y ↔ f.symm y ∈ e.source := by
  constructor
  · intro h
    rw [← h]
    exact e.map_target hy
  · intro h
    have hval : e (f.symm y) = y := by
      calc
        e (f.symm y) = F (f.symm y) := congrFun he.symm _
        _ = f (f.symm y) := congrFun hf _
        _ = y := f.right_inv hy'
    exact e.injOn (e.map_target hy) h ((e.right_inv hy).trans hval.symm)

private theorem inverse_agreement [T2Space X]
    (F : X → Y) (e f : OpenPartialHomeomorph X Y)
    (he : F = ⇑e) (hf : F = ⇑f)
    (V : Set Y) (hc : IsPreconnected V)
    (h₁ : V ⊆ e.target) (h₂ : V ⊆ f.target)
    (a : Y) (ha : a ∈ V) (h : f.symm a ∈ e.source) :
    EqOn e.symm f.symm V := by
  let : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hc
  let u : V → X := fun y => e.symm y.val
  let v : V → X := fun y => f.symm y.val
  have hu : Continuous u :=
    continuousOn_iff_continuous_domRestrict.mp (e.continuousOn_symm.mono h₁)
  have hv : Continuous v :=
    continuousOn_iff_continuous_domRestrict.mp (f.continuousOn_symm.mono h₂)
  let S : Set V := {y | u y = v y}
  have hS : S = v ⁻¹' e.source := by
    ext y
    exact inverse_equal_iff_mem F e f he hf y.val (h₁ y.property) (h₂ y.property)
  have hcl : IsClosed S := isClosed_eq hu hv
  have hop : IsOpen S := hS.symm ▸ e.open_source.preimage hv
  have hmem : (⟨a,ha⟩ : V) ∈ S := by
    rw [hS]
    exact h
  have hall : S = univ := IsClopen.eq_univ ⟨hcl,hop⟩ ⟨_,hmem⟩
  intro y hy
  change (⟨y,hy⟩ : V) ∈ S
  rw [hall]
  exact mem_univ _

private theorem open_image_of_open_local
    (F : X → Y) (W : Set X) (hW : IsOpen W)
    (hl : IsLocalHomeomorphOn F W) : IsOpen (F '' W) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  rw [← hl.map_nhds_eq hx]
  exact Filter.image_mem_map (hW.mem_nhds hx)

end Branches

section Shrinking

variable {B X Y : Type} [TopologicalSpace X] [MetricSpace Y]

-- The radius controls two different neighborhoods. The image of the
-- branch supplies all lifts in the larger ball. The embedding ensures
-- that every axis point in that ball uses this particular lift.
private structure Branch (i : B → Y) (z : B → X) (F : X → Y)
    (U : Set X) (b : B) where
  chart : OpenPartialHomeomorph X Y
  forward : F = ⇑chart
  center : z b ∈ chart.source
  inside : chart.source ⊆ U
  radius : ℝ
  positive : 0 < radius
  large : Metric.ball (i b) (3 * radius) ⊆ chart.target
  axis : ∀ c, i c ∈ Metric.ball (i b) (3 * radius) → z c ∈ chart.source
  small : Set Y
  small_open : IsOpen small
  small_center : i b ∈ small
  small_connected : IsConnected small
  small_bound : small ⊆ Metric.ball (i b) radius

private theorem branch_exists [TopologicalSpace B] [LocallyConnectedSpace Y]
    (i : B → Y) (hi : IsEmbedding i)
    (z : B → X) (hz : Continuous z) (F : X → Y)
    (hiF : ∀ b, F (z b) = i b) (hl : IsLocalHomeomorphOn F (range z))
    (U : Set X) (hU : IsOpen U) (hzu : range z ⊆ U) (b : B) :
    Nonempty (Branch i z F U b) := by
  obtain ⟨e₀,h₀,he₀⟩ := hl (z b) (mem_range_self b)
  let e := e₀.restrOpen U hU
  have he : F = ⇑e := he₀
  have hzb : z b ∈ e.source := ⟨h₀,hzu (mem_range_self b)⟩
  have htarget : i b ∈ e.target := by
    rw [← hiF b, he]
    exact e.map_source hzb
  obtain ⟨T,hT,hpre⟩ :=
    hi.isInducing.isOpen_iff.mp (e.open_source.preimage hz)
  have hTb : i b ∈ T := by
    change b ∈ i ⁻¹' T
    rw [hpre]
    exact hzb
  have hN : e.target ∩ T ∈ 𝓝 (i b) :=
    (e.open_target.inter hT).mem_nhds ⟨htarget,hTb⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hN
  let r := δ / 3
  have hr : 0 < r := div_pos hδ (by norm_num)
  have hlarge : Metric.ball (i b) (3 * r) ⊆ e.target ∩ T := by
    have heq : 3 * r = δ := by unfold r; ring
    rw [heq]
    exact hball
  obtain ⟨V,hV,hVo,hVc,hVconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace Y) (i b) _ (Metric.ball_mem_nhds _ hr)
  refine ⟨⟨e,he,hzb,?_,r,hr,?_,?_,V,hVo,hVc,hVconn,hV⟩⟩
  · exact fun _ hx => hx.2
  · exact fun _ hy => (hlarge hy).1
  · intro c hc
    change c ∈ z ⁻¹' e.source
    rw [← hpre]
    exact (hlarge hc).2

variable {i : B → Y} {z : B → X} {F : X → Y} {U : Set X} {b c : B}

private theorem small_in_target (p : Branch i z F U b) :
    p.small ⊆ p.chart.target := by
  intro y hy
  apply p.large
  have h := Metric.mem_ball.mp (p.small_bound hy)
  exact Metric.mem_ball.mpr (by linarith [p.positive])

-- A common value witnesses the distance between centers. All of the
-- smaller connected neighborhood, including its center, is therefore
-- covered by the larger inverse branch.
private theorem smaller_in_large (p : Branch i z F U b) (q : Branch i z F U c)
    (hle : q.radius ≤ p.radius) (a : Y) (ha : a ∈ p.small) (ha' : a ∈ q.small) :
    q.small ⊆ Metric.ball (i b) (3 * p.radius) := by
  have hp : dist a (i b) < p.radius := Metric.mem_ball.mp (p.small_bound ha)
  have hq : dist (i c) a < q.radius := by
    rw [dist_comm]
    exact Metric.mem_ball.mp (q.small_bound ha')
  have hcenters : dist (i c) (i b) < 2 * p.radius := by
    linarith [dist_triangle (i c) a (i b)]
  intro y hy
  have hyq : dist y (i c) < q.radius := Metric.mem_ball.mp (q.small_bound hy)
  exact Metric.mem_ball.mpr (by linarith [dist_triangle y (i c) (i b)])

private def piece (p : Branch i z F U b) : Set X :=
  p.chart.source ∩ F ⁻¹' p.small

private theorem piece_open (p : Branch i z F U b) : IsOpen (piece p) := by
  change IsOpen (p.chart.source ∩ F ⁻¹' p.small)
  have hcont : ContinuousOn F p.chart.source :=
    p.chart.continuousOn.congr (fun x _ => congrFun p.forward x)
  exact hcont.isOpen_inter_preimage p.chart.open_source p.small_open

private theorem piece_left_inverse (p : Branch i z F U b)
    {x : X} (hx : x ∈ piece p) : p.chart.symm (F x) = x := by
  calc
    p.chart.symm (F x) = p.chart.symm (p.chart x) :=
      congrArg p.chart.symm (congrFun p.forward x)
    _ = x := p.chart.left_inv hx.1

private theorem ordered_overlap [T2Space X] (hiF : ∀ t, F (z t) = i t)
    (p : Branch i z F U b) (q : Branch i z F U c)
    (hle : q.radius ≤ p.radius)
    {x y : X} (hx : x ∈ piece p) (hy : y ∈ piece q)
    (hxy : F x = F y) : x = y := by
  have hx' : F y ∈ p.small := hxy ▸ (show F x ∈ p.small from hx.2)
  have hy' : F y ∈ q.small := hy.2
  have hsub := smaller_in_large p q hle (F y) hx' hy'
  have htarget : q.small ⊆ p.chart.target := hsub.trans p.large
  have hcenter : z c ∈ p.chart.source := p.axis c (hsub q.small_center)
  have hq : q.chart.symm (i c) = z c := by
    have hzc : z c ∈ piece q :=
      ⟨q.center,show F (z c) ∈ q.small from (hiF c).symm ▸ q.small_center⟩
    rw [← hiF c]
    exact piece_left_inverse q hzc
  have hagree := inverse_agreement F p.chart q.chart p.forward q.forward
    q.small q.small_connected.isPreconnected htarget (small_in_target q)
    (i c) q.small_center (hq.symm ▸ hcenter)
  calc
    x = p.chart.symm (F x) := (piece_left_inverse p hx).symm
    _ = p.chart.symm (F y) := congrArg p.chart.symm hxy
    _ = q.chart.symm (F y) := hagree hy'
    _ = y := piece_left_inverse q hy

private theorem injective_union [T2Space X] (hiF : ∀ t, F (z t) = i t)
    (p : ∀ t, Branch i z F U t) :
    InjOn F (⋃ t, piece (p t)) := by
  intro x hx y hy hxy
  obtain ⟨b,hb⟩ := mem_iUnion.mp hx
  obtain ⟨c,hc⟩ := mem_iUnion.mp hy
  rcases le_total (p c).radius (p b).radius with h | h
  · exact ordered_overlap hiF (p b) (p c) h hb hc hxy
  · exact (ordered_overlap hiF (p c) (p b) h hc hb hxy.symm).symm

private theorem shrink_along_embedding [TopologicalSpace B]
    [T2Space X] [LocallyConnectedSpace Y]
    (i : B → Y) (hi : IsEmbedding i)
    (z : B → X) (hz : Continuous z) (F : X → Y)
    (hiF : ∀ b, F (z b) = i b) (hl : IsLocalHomeomorphOn F (range z))
    (U : Set X) (hU : IsOpen U) (hzu : range z ⊆ U) :
    ∃ W : Set X, IsOpen W ∧ range z ⊆ W ∧ W ⊆ U ∧
      InjOn F W ∧ IsLocalHomeomorphOn F W ∧ IsOpen (F '' W) ∧
      ∀ x ∈ W, ∀ b, F x = i b ↔ x = z b := by
  let p : ∀ b, Branch i z F U b :=
    fun b => Classical.choice (branch_exists i hi z hz F hiF hl U hU hzu b)
  let W := ⋃ b, piece (p b)
  have ho : IsOpen W := isOpen_iUnion (fun b => piece_open (p b))
  have hc : range z ⊆ W := by
    rintro _ ⟨b,rfl⟩
    refine mem_iUnion.mpr ⟨b,(p b).center,?_⟩
    change F (z b) ∈ (p b).small
    rw [hiF b]
    exact (p b).small_center
  have hs : W ⊆ U := by
    intro x hx
    obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    exact (p b).inside hb.1
  have hj : InjOn F W := injective_union hiF p
  have hlocal : IsLocalHomeomorphOn F W := by
    intro x hx
    obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    exact ⟨(p b).chart,hb.1,(p b).forward⟩
  refine ⟨W,ho,hc,hs,hj,hlocal,open_image_of_open_local F W ho hlocal,?_⟩
  intro x hx b
  constructor
  · intro h
    exact hj hx (hc (mem_range_self b)) (h.trans (hiF b).symm)
  · rintro rfl
    exact hiF b

end Shrinking

/-- A single injective open neighborhood of the entire lifted surface.
The construction works in every prescribed open neighborhood of the lift.
No lower bound on the radii along either end is needed. -/
theorem injective_neighborhood_of_surface_lift :
    ∀ {K : Representative} (d : ImmersedDisk K) (G : Completion.Geometry d)
    {X : Type} [TopologicalSpace X] [T2Space X]
    (z : Completion.Surface d → X) (F : X → Completion.Ambient d),
    Continuous z →
    (∀ b, F (z b) = Completion.surfaceMap d b) →
    IsLocalHomeomorphOn F (range z) →
    ∀ U : Set X, IsOpen U → range z ⊆ U →
      ∃ W : Set X, IsOpen W ∧ range z ⊆ W ∧ W ⊆ U ∧
        InjOn F W ∧ IsLocalHomeomorphOn F W ∧ IsOpen (F '' W) ∧
        ∀ x ∈ W, ∀ b, F x = Completion.surfaceMap d b ↔ x = z b := by
  intro K d G X tX hX z F hz hiF hl U hU hzu
  let : T2Space (Completion.Ambient d) := G.ambientT2
  let : SecondCountableTopology (Completion.Ambient d) :=
    G.ambientSecondCountable
  let := G.ambientCharts
  let : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient d)
  let : TopologicalSpace.MetrizableSpace (Completion.Ambient d) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (Completion.Ambient d)
  let : MetricSpace (Completion.Ambient d) :=
    TopologicalSpace.metrizableSpaceMetric (Completion.Ambient d)
  let : LocallyConnectedSpace (Completion.Ambient d) :=
    ChartedSpace.locallyConnectedSpace (Model 4) (Completion.Ambient d)
  have hi := CompletionSurfaceTopology.completion_surface_closed_embedding d
  exact shrink_along_embedding (Completion.surfaceMap d) hi.isEmbedding
    z hz F hiF hl U hU hzu

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (G : Completion.Geometry d)
    {X : Type} [TopologicalSpace X] [T2Space X]
    (z : Completion.Surface d → X) (F : X → Completion.Ambient d),
    Continuous z →
    (∀ b, F (z b) = Completion.surfaceMap d b) →
    IsLocalHomeomorphOn F (range z) →
    ∀ U : Set X, IsOpen U → range z ⊆ U →
      ∃ W : Set X, IsOpen W ∧ range z ⊆ W ∧ W ⊆ U ∧
        InjOn F W ∧ IsLocalHomeomorphOn F W ∧ IsOpen (F '' W) ∧
        ∀ x ∈ W, ∀ b, F x = Completion.surfaceMap d b ↔ x = z b := injective_neighborhood_of_surface_lift

end KnotHolonomy.ProofExecution20261113.OriginalEmbeddedSurfaceHasAnInjectiveOpenLift
