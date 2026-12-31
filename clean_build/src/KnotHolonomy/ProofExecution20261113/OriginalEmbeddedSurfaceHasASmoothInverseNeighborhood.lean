import KnotHolonomy.ProofExecution20261113.OriginalEmbeddedSurfaceHasAnInjectiveOpenLift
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

open KnotHolonomy.ProofExecution20261113.OriginalEmbeddedSurfaceHasAnInjectiveOpenLift

namespace KnotHolonomy.ProofExecution20261113.OriginalEmbeddedSurfaceHasASmoothInverseNeighborhood

section LocalInverse

variable {E E' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H']
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H X] [ChartedSpace H' Y]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

-- Restrict to the smooth locus before applying the topological shrinking
-- theorem. This keeps the whole open source in the domain of local
-- diffeomorphism without requiring that F be smooth on the original U.
private theorem open_smooth_locus (F : X → Y) :
    IsOpen {x | IsLocalDiffeomorphAt I J ∞ F x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨e,hx',he⟩ := (show IsLocalDiffeomorphAt I J ∞ F x from hx)
  exact Filter.mem_of_superset (e.open_source.mem_nhds hx')
    (fun _ hy => ⟨e,hy,he⟩)

private theorem smooth_open_restriction {B : Type}
    (z : B → X) (F : X → Y)
    (hl : ∀ b, IsLocalDiffeomorphAt I J ∞ F (z b))
    (U : Set X) (hU : IsOpen U) (hzu : range z ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ range z ⊆ V ∧ V ⊆ U ∧
      IsLocalDiffeomorphOn I J ∞ F V := by
  let V := U ∩ {x | IsLocalDiffeomorphAt I J ∞ F x}
  have hV : IsOpen V := hU.inter (open_smooth_locus I J F)
  have hsub : range z ⊆ V := by
    rintro _ ⟨b,rfl⟩
    exact ⟨hzu (mem_range_self b),hl b⟩
  exact ⟨V,hV,hsub,inter_subset_left,fun x => x.property.2⟩

-- The arbitrarily extended set-theoretic inverse agrees locally on
-- the *ambient* target with the smooth inverse chosen at x. Indeed the
-- latter maps a neighborhood of F x back into W, where F is injective.
private theorem inverse_eventually_local [Nonempty X]
    (F : X → Y) (W : Set X) (ho : IsOpen W) (hj : InjOn F W)
    (x : X) (hx : x ∈ W) (hd : IsLocalDiffeomorphAt I J ∞ F x) :
    invFunOn F W =ᶠ[𝓝 (F x)] hd.localInverse := by
  have hfix : hd.localInverse (F x) = x :=
    hd.localInverse_left_inv hd.localInverse_mem_target
  have hW : W ∈ 𝓝 (hd.localInverse (F x)) := by
    rw [hfix]
    exact ho.mem_nhds hx
  have hback : hd.localInverse ⁻¹' W ∈ 𝓝 (F x) :=
    hd.continuousAt_localInverse.preimage_mem_nhds hW
  have htarget : hd.localInverse.source ∈ 𝓝 (F x) :=
    hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source
  filter_upwards [hback,htarget] with y hy hyt
  have hmem : hd.localInverse y ∈ W := hy
  have hval : F (hd.localInverse y) = y := hd.localInverse_right_inv hyt
  calc
    invFunOn F W y = invFunOn F W (F (hd.localInverse y)) :=
      congrArg (invFunOn F W) hval.symm
    _ = hd.localInverse y := hj.leftInvOn_invFunOn hmem

private theorem smooth_inverse_on_image [Nonempty X]
    (F : X → Y) (W : Set X) (ho : IsOpen W) (hj : InjOn F W)
    (hl : IsLocalDiffeomorphOn I J ∞ F W) :
    ContMDiffOn J I ∞ (invFunOn F W) (F '' W) := by
  rintro _ ⟨x,hx,rfl⟩
  have hd : IsLocalDiffeomorphAt I J ∞ F x := hl ⟨x,hx⟩
  have heq := inverse_eventually_local I J F W ho hj x hx hd
  have hinv : ContMDiffAt J I ∞ (invFunOn F W) (F x) :=
    hd.contMDiffAt_localInverse.congr_of_eventuallyEq heq
  exact hinv.contMDiffWithinAt

private def smooth_inverse_chart [Nonempty X]
    (F : X → Y) (W : Set X) (ho : IsOpen W) (hj : InjOn F W)
    (ht : IsOpen (F '' W)) (hl : IsLocalDiffeomorphOn I J ∞ F W) :
    PartialDiffeomorph I J X Y ∞ where
  toPartialEquiv := hj.toPartialEquiv
  open_source := ho
  open_target := ht
  contMDiffOn_toFun := hl.contMDiffOn
  contMDiffOn_invFun := smooth_inverse_on_image I J F W ho hj hl

end LocalInverse

section Axis

variable {E E' E'' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H H' H'' : Type}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {X Y B : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  [ChartedSpace H X] [ChartedSpace H' Y] [ChartedSpace H'' B]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  (L : ModelWithCorners ℝ E'' H'')

-- Use only agreement on the source in the axis identities. In particular,
-- the arbitrary values of the two total functions outside the open sets
-- play no role when these identities are used by a normal bundle.
private theorem inverse_reads_source
    (D : PartialDiffeomorph I J X Y ∞) (F : X → Y)
    (hF : EqOn D F D.source) (x : X) (hx : x ∈ D.source) :
    D.symm (F x) = x := by
  rw [← hF hx]
  exact D.left_inv hx

private theorem inverse_reads_axis
    (D : PartialDiffeomorph I J X Y ∞) (F : X → Y)
    (hF : EqOn D F D.source)
    {A : Type} (z : A → X) (i : A → Y)
    (hz : range z ⊆ D.source) (hi : ∀ b, F (z b) = i b) :
    range i ⊆ D.target ∧ ∀ b, D.symm (i b) = z b := by
  have hc : ∀ b, z b ∈ D.source := fun b => hz (mem_range_self b)
  constructor
  · rintro _ ⟨b,rfl⟩
    rw [← hi b, ← hF (hc b)]
    exact D.map_source (hc b)
  · intro b
    rw [← hi b]
    exact inverse_reads_source D F hF (z b) (hc b)

private theorem smooth_projection
    (D : PartialDiffeomorph I J X Y ∞) (F : X → Y)
    (hF : EqOn D F D.source)
    (z : B → X) (i : B → Y)
    (hinv : ∀ b, D.symm (i b) = z b)
    (π : X → B) (hπ : ContMDiff I L ∞ π)
    (hfix : ∀ b, π (z b) = b) :
    ContMDiffOn J L ∞ (π ∘ D.symm) D.target ∧
    (∀ b, (π ∘ D.symm) (i b) = b) ∧
    ∀ x ∈ D.source, (π ∘ D.symm) (F x) = π x := by
  have hs : ContMDiffOn J I ∞ D.symm D.target := D.contMDiffOn_invFun
  refine ⟨hπ.comp_contMDiffOn hs,?_,?_⟩
  · intro b
    change π (D.symm (i b)) = b
    rw [hinv b]
    exact hfix b
  · intro x hx
    exact congrArg π (inverse_reads_source D F hF x hx)

-- A compact test family needs continuity only along the zero section.
-- Taking the interior first lets the tube lemma use exactly these pointwise
-- hypotheses, even when the map is discontinuous away from that section.
private theorem common_disk_in_source
    (D : PartialDiffeomorph I J X Y ∞) (F : X → Y)
    (hF : EqOn D F D.source)
    {A : Type} [TopologicalSpace A] (C : Set A) (hc : IsCompact C)
    (j : A × Model 2 → X) (hj : ∀ a ∈ C, ContinuousAt j (a,0))
    (hcenter : ∀ a ∈ C, j (a,0) ∈ D.source) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ C, ∀ u : Model 2, ‖u‖ < ε →
      j (a,u) ∈ D.source ∧ D.symm (F (j (a,u))) = j (a,u) := by
  let O := interior (j ⁻¹' D.source)
  have hsub : C ×ˢ ({0} : Set (Model 2)) ⊆ O := by
    rintro ⟨a,u⟩ ⟨ha,hu⟩
    have he : u = 0 := mem_singleton_iff.mp hu
    subst u
    exact mem_interior_iff_mem_nhds.mpr
      ((hj a ha).preimage_mem_nhds (D.open_source.mem_nhds (hcenter a ha)))
  have hopen : IsOpen O := isOpen_interior
  obtain ⟨U,V,_,hV,hCU,h0V,hUV⟩ :=
    generalized_tube_lemma hc isCompact_singleton hopen hsub
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton 0))
  refine ⟨ε,hε,?_⟩
  intro a ha u hu
  have huV : u ∈ V := by
    apply hball
    rw [Metric.mem_ball,dist_zero_right]
    exact hu
  have hmem : (a,u) ∈ O := hUV ⟨hCU ha,huV⟩
  have hsource : (a,u) ∈ j ⁻¹' D.source := interior_subset hmem
  exact ⟨hsource,inverse_reads_source D F hF (j (a,u)) hsource⟩

end Axis

/-- The same inverse chart contains every lifted point. Any smooth
projection from the lifted space that is left inverse to the lift
therefore gives a smooth retraction on this one open target. -/
theorem smooth_inverse_neighborhood_of_surface_lift :
    ∀ {K : Representative} (d : ImmersedDisk K) (G : Completion.Geometry d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H X]
    (z : Completion.Surface d → X) (F : X → Completion.Ambient d),
    letI := G.ambientCharts
    letI := G.surfaceCharts
    Continuous z →
    (∀ b, F (z b) = Completion.surfaceMap d b) →
    (∀ b, IsLocalDiffeomorphAt I (𝓡 4) ∞ F (z b)) →
    ∀ U : Set X, IsOpen U → range z ⊆ U →
      ∃ D : PartialDiffeomorph I (𝓡 4) X (Completion.Ambient d) ∞,
        range z ⊆ D.source ∧ D.source ⊆ U ∧ EqOn D F D.source ∧
        D.target = F '' D.source ∧ range (Completion.surfaceMap d) ⊆ D.target ∧
        (∀ b, D.symm (Completion.surfaceMap d b) = z b) ∧
        (∀ x ∈ D.source, ∀ b, F x = Completion.surfaceMap d b ↔ x = z b) ∧
        (∀ π : X → Completion.Surface d, ContMDiff I (𝓡 2) ∞ π →
          (∀ b, π (z b) = b) →
          ContMDiffOn (𝓡 4) (𝓡 2) ∞ (π ∘ D.symm) D.target ∧
          (∀ b, (π ∘ D.symm) (Completion.surfaceMap d b) = b) ∧
          ∀ x ∈ D.source, (π ∘ D.symm) (F x) = π x) ∧
        ∀ {B : Type} [TopologicalSpace B] (C : Set B), IsCompact C →
          ∀ J : B × Model 2 → X, (∀ b ∈ C, ContinuousAt J (b,0)) →
            (∀ b ∈ C, J (b,0) ∈ range z) →
            ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ C, ∀ u : Model 2, ‖u‖ < ε →
              J (b,u) ∈ D.source ∧ D.symm (F (J (b,u))) = J (b,u) := by
  intro K d G E nE sE H tH I X tX hX cX z F
  let := G.ambientCharts
  let := G.surfaceCharts
  intro hz hiF hl U hU hzu
  obtain ⟨V,hV,hzV,hVU,hlocalV⟩ :=
    smooth_open_restriction I (𝓡 4) z F hl U hU hzu
  have htop : IsLocalHomeomorphOn F (range z) :=
    hlocalV.isLocalHomeomorphOn.mono hzV
  obtain ⟨W,hW,hzW,hWV,hj,_,ht,haxis⟩ :=
    injective_neighborhood_of_surface_lift d G z F hz hiF htop V hV hzV
  have hlocalW : IsLocalDiffeomorphOn I (𝓡 4) ∞ F W :=
    fun x => hlocalV ⟨x.val,hWV x.property⟩
  -- The inverse is a total function. Its default value can be chosen
  -- from the actual surface, without an extra assumption on X.
  let : Nonempty X := ⟨z (Completion.outerSurfaceEnd d (1,Completion.endTimeZero))⟩
  let D : PartialDiffeomorph I (𝓡 4) X (Completion.Ambient d) ∞ :=
    smooth_inverse_chart I (𝓡 4) F W hW hj ht hlocalW
  have hsource : D.source = W := rfl
  have htarget : D.target = F '' D.source := rfl
  have hF : EqOn D F D.source := fun _ _ => rfl
  have hinside : D.source ⊆ U := by
    rw [hsource]
    exact hWV.trans hVU
  have hcontains : range z ⊆ D.source := by
    rw [hsource]
    exact hzW
  obtain ⟨himage,hinv⟩ := inverse_reads_axis D F hF z
    (Completion.surfaceMap d) hcontains hiF
  refine ⟨D,hcontains,hinside,hF,htarget,himage,hinv,?_,?_,?_⟩
  · rw [hsource]
    exact haxis
  · intro π hπ hfix
    exact smooth_projection (𝓡 2) D F hF z (Completion.surfaceMap d)
      hinv π hπ hfix
  · intro B tB C hc J hj hcenter
    exact common_disk_in_source D F hF C hc J hj
      (fun b hb => hcontains (hcenter b hb))

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (G : Completion.Geometry d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H X]
    (z : Completion.Surface d → X) (F : X → Completion.Ambient d),
    letI := G.ambientCharts
    letI := G.surfaceCharts
    Continuous z →
    (∀ b, F (z b) = Completion.surfaceMap d b) →
    (∀ b, IsLocalDiffeomorphAt I (𝓡 4) ∞ F (z b)) →
    ∀ U : Set X, IsOpen U → range z ⊆ U →
      ∃ D : PartialDiffeomorph I (𝓡 4) X (Completion.Ambient d) ∞,
        range z ⊆ D.source ∧ D.source ⊆ U ∧ EqOn D F D.source ∧
        D.target = F '' D.source ∧ range (Completion.surfaceMap d) ⊆ D.target ∧
        (∀ b, D.symm (Completion.surfaceMap d b) = z b) ∧
        (∀ x ∈ D.source, ∀ b, F x = Completion.surfaceMap d b ↔ x = z b) ∧
        (∀ π : X → Completion.Surface d, ContMDiff I (𝓡 2) ∞ π →
          (∀ b, π (z b) = b) →
          ContMDiffOn (𝓡 4) (𝓡 2) ∞ (π ∘ D.symm) D.target ∧
          (∀ b, (π ∘ D.symm) (Completion.surfaceMap d b) = b) ∧
          ∀ x ∈ D.source, (π ∘ D.symm) (F x) = π x) ∧
        ∀ {B : Type} [TopologicalSpace B] (C : Set B), IsCompact C →
          ∀ J : B × Model 2 → X, (∀ b ∈ C, ContinuousAt J (b,0)) →
            (∀ b ∈ C, J (b,0) ∈ range z) →
            ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ C, ∀ u : Model 2, ‖u‖ < ε →
              J (b,u) ∈ D.source ∧ D.symm (F (J (b,u))) = J (b,u) := smooth_inverse_neighborhood_of_surface_lift

end KnotHolonomy.ProofExecution20261113.OriginalEmbeddedSurfaceHasASmoothInverseNeighborhood
