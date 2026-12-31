import KnotHolonomy.ProofExecution20261113.OriginalClosedEndsDetectTheAmbientEndRegion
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

open CompletionNormalMetricSeam CompletionNativeEndNormalMetric
open OriginalClosedEndsDetectTheAmbientEndRegion

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothInverseExtendsAlongBothOpenEnds

section Union

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (F : X → Y) (S E : Set X) (H : Set Y)

-- On the closed region we keep old lifts only where the given end
-- inverse is already unique. New lifts are admitted over the interior.
private def extendedSource : Set X :=
  (S ∩ (E ∪ F ⁻¹' Hᶜ)) ∪ (E ∩ F ⁻¹' interior H)

private theorem extended_open (hS : IsOpen S) (hE : IsOpen E)
    (hH : IsClosed H) (hc : ContinuousOn F S) (he : ContinuousOn F E) :
    IsOpen (extendedSource F S E H) := by
  have outside : IsOpen (S ∩ F ⁻¹' Hᶜ) :=
    hc.isOpen_inter_preimage hS hH.isOpen_compl
  have inside : IsOpen (E ∩ F ⁻¹' interior H) :=
    he.isOpen_inter_preimage hE isOpen_interior
  unfold extendedSource
  rw [inter_union_distrib_left]
  exact ((hS.inter hE).union outside).union inside

omit [TopologicalSpace X] in
private theorem extended_on_region {x : X}
    (hx : x ∈ extendedSource F S E H) (hy : F x ∈ H) : x ∈ E := by
  rcases hx with ⟨_, hx | hx⟩ | ⟨hx,_⟩
  · exact hx
  · exact (hx hy).elim
  · exact hx

omit [TopologicalSpace X] in
private theorem extended_off_region {x : X}
    (hx : x ∈ extendedSource F S E H) (hy : F x ∉ H) : x ∈ S := by
  rcases hx with ⟨hx,_⟩ | ⟨_,hx⟩
  · exact hx
  · exact (hy (interior_subset hx)).elim

omit [TopologicalSpace X] in
private theorem extended_injective (hj : InjOn F S) (he : InjOn F E) :
    InjOn F (extendedSource F S E H) := by
  intro x hx y hy hxy
  by_cases h : F x ∈ H
  · have h' : F y ∈ H := hxy ▸ h
    exact he (extended_on_region F S E H hx h)
      (extended_on_region F S E H hy h') hxy
  · have h' : F y ∉ H := hxy ▸ h
    exact hj (extended_off_region F S E H hx h)
      (extended_off_region F S E H hy h') hxy

omit [TopologicalSpace X] in
private theorem extended_contains_axis {B : Type} (z : B → X)
    (hz : range z ⊆ S) (he : ∀ p, F (z p) ∈ H → z p ∈ E) :
    range z ⊆ extendedSource F S E H := by
  rintro _ ⟨p,rfl⟩
  refine Or.inl ⟨hz (mem_range_self p),?_⟩
  by_cases hp : F (z p) ∈ H
  · exact Or.inl (he p hp)
  · exact Or.inr hp

private theorem open_image_of_open_local
    (W : Set X) (hW : IsOpen W)
    (hl : IsLocalHomeomorphOn F W) : IsOpen (F '' W) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  rw [← hl.map_nhds_eq hx]
  exact Filter.image_mem_map (hW.mem_nhds hx)

end Union

section LocalInverse

variable {E E' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H']
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H X] [ChartedSpace H' Y]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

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


private theorem extend_chart [Nonempty X]
    (F : X → Y) (D : PartialDiffeomorph I J X Y ∞) (hD : EqOn D F D.source)
    (U : Set X) (ho : IsOpen U) (hj : InjOn F U)
    (hl : IsLocalDiffeomorphOn I J ∞ F U) (C : Set Y) (hC : IsClosed C) :
    ∃ T : PartialDiffeomorph I J X Y ∞,
      T.source = extendedSource F D.source U C ∧ EqOn T F T.source ∧
      T.target = F '' T.source := by
  have hld : IsLocalDiffeomorphOn I J ∞ F D.source :=
    fun x => ⟨D,x.property,hD.symm⟩
  have hjd : InjOn F D.source := by
    intro x hx y hy hxy
    have heq : D x = D y := (hD hx).trans (hxy.trans (hD hy).symm)
    exact (D.left_inv hx).symm.trans ((congrArg D.symm heq).trans (D.left_inv hy))
  let W := extendedSource F D.source U C
  have hW : IsOpen W := extended_open F D.source U C D.open_source ho hC
    hld.contMDiffOn.continuousOn hl.contMDiffOn.continuousOn
  have hi : InjOn F W := extended_injective F D.source U C hjd hj
  have hlocal : IsLocalDiffeomorphOn I J ∞ F W := by
    intro x
    rcases x.property with h | h
    · exact hld ⟨x.val,h.1⟩
    · exact hl ⟨x.val,h.1⟩
  have ht := open_image_of_open_local F W hW hlocal.isLocalHomeomorphOn
  exact ⟨smooth_inverse_chart I J F W hW hi ht hlocal,rfl,fun _ _ => rfl,rfl⟩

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


end Axis

theorem smooth_inverse_extends_along_both_open_ends :
∀ {K : Representative} (d : ImmersedDisk K) (G : Completion.Geometry d)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {B : Type} [TopologicalSpace B] (I : ModelWithCorners ℝ A B)
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace B X]
    (z : Completion.Surface d → X) (F : X → Completion.Ambient d),
    letI := G.ambientCharts
    letI := G.surfaceCharts
    let H := range (Completion.ambientEnd d)
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    ∀ D : PartialDiffeomorph I (𝓡 4) X (Completion.Ambient d) ∞,
    range z ⊆ D.source → EqOn D F D.source →
    ∀ E : Set X, IsOpen E → InjOn F E → IsLocalDiffeomorphOn I (𝓡 4) ∞ F E →
    (∀ p ∈ closedEnds d, z p ∈ E) →
    ∃ T : PartialDiffeomorph I (𝓡 4) X (Completion.Ambient d) ∞,
      T.source = (D.source ∩ (E ∪ F ⁻¹' Hᶜ)) ∪ (E ∩ F ⁻¹' interior H) ∧
      range z ⊆ T.source ∧ EqOn T F T.source ∧ T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ E, F x ∈ interior H → x ∈ T.source ∧ F x ∈ T.target ∧
        T.symm (F x) = x) ∧
      (∀ e (p : Circle × Completion.PositiveTime) (v : Model 2) (x : X),
        x ∈ E → F x = seamDiskMap d e (p.1,positiveToSeam d p.2) v →
        x ∈ T.source ∧ endDiskMap d e p v ∈ T.target ∧
        T.symm (seamDiskMap d e (p.1,positiveToSeam d p.2) v) = x ∧
        T.symm (endDiskMap d e p v) = x) ∧
      ∀ π : X → Completion.Surface d, ContMDiff I (𝓡 2) ∞ π →
        (∀ p, π (z p) = p) →
        ContMDiffOn (𝓡 4) (𝓡 2) ∞ (π ∘ T.symm) T.target ∧
        (∀ p, (π ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
        (∀ x ∈ T.source, (π ∘ T.symm) (F x) = π x) ∧
        ∀ (e : Bool) (r : ℝ) (J : (Circle × Completion.PositiveTime) → Model 2 → X),
          (∀ p v, ‖v‖ < r → J p v ∈ E ∧
            F (J p v) = seamDiskMap d e (p.1,positiveToSeam d p.2) v ∧
            π (J p v) = seamSurface d e (p.1,positiveToSeam d p.2)) →
          ∀ p v, ‖v‖ < r → J p v ∈ T.source ∧ endDiskMap d e p v ∈ T.target ∧
            T.symm (endDiskMap d e p v) = J p v ∧
            (π ∘ T.symm) (endDiskMap d e p v) = endSurface d e p := by
  intro K d G A nA sA B tB I X tX hX cX z F
  let := G.ambientCharts
  let := G.surfaceCharts
  let H := range (Completion.ambientEnd d)
  dsimp only
  intro haxis D hz hD E ho hj hl he
  obtain ⟨hH,hpre,hpositive,_,_⟩ := closed_ends_detect_the_ambient_end_region d
  have hzE : ∀ p, F (z p) ∈ H → z p ∈ E := by
    intro p hp
    rw [haxis] at hp
    exact he p ((hpre p).mp hp)
  let : Nonempty X := ⟨z (Completion.outerSurfaceEnd d (1,Completion.endTimeZero))⟩
  obtain ⟨T,hs,hF,ht⟩ := extend_chart I (𝓡 4) F D hD E ho hj hl H hH
  have hzT : range z ⊆ T.source := by
    rw [hs]
    exact extended_contains_axis F D.source E H z hz hzE
  obtain ⟨himage,hinv⟩ := inverse_reads_axis T F hF z
    (Completion.surfaceMap d) hzT haxis
  have read : ∀ x ∈ T.source, T.symm (F x) = x := inverse_reads_source T F hF
  have inside : ∀ x ∈ E, F x ∈ interior H → x ∈ T.source ∧ F x ∈ T.target ∧
      T.symm (F x) = x := by
    intro x hx hy
    have hsx : x ∈ T.source := by
      rw [hs]
      exact Or.inr ⟨hx,hy⟩
    exact ⟨hsx,by rw [ht]; exact ⟨x,hsx,rfl⟩,read x hsx⟩
  have hdisk : ∀ e (p : Circle × Completion.PositiveTime) (v : Model 2) (x : X),
      x ∈ E → F x = seamDiskMap d e (p.1,positiveToSeam d p.2) v →
      x ∈ T.source ∧ endDiskMap d e p v ∈ T.target ∧
      T.symm (seamDiskMap d e (p.1,positiveToSeam d p.2) v) = x ∧
      T.symm (endDiskMap d e p v) = x := by
    intro e p v x hx hv
    have hp := hpositive e p
    have hy : F x ∈ interior H := hv.symm ▸ (hp.2.2.2 v).2.1
    have hend : F x = endDiskMap d e p v := hv.trans (congrFun hp.2.2.1 v)
    obtain ⟨hxs,hxt,hxi⟩ := inside x hx hy
    rw [← hend,← hv]
    exact ⟨hxs,hxt,hxi,hxi⟩
  refine ⟨T,hs,hzT,hF,ht,himage,hinv,read,?_,inside,hdisk,?_⟩
  · intro y hy
    exact (hF (show T.symm y ∈ T.source from T.map_target hy)).symm.trans (T.right_inv hy)
  · intro π hπ hfix
    obtain ⟨hsmooth,hbase,hread⟩ := smooth_projection (𝓡 2) T F hF z
      (Completion.surfaceMap d) hinv π hπ hfix
    refine ⟨hsmooth,hbase,hread,?_⟩
    intro e r J hJ p v hv
    obtain ⟨heJ,hfJ,hπJ⟩ := hJ p v hv
    obtain ⟨hsJ,htJ,_,hiJ⟩ := hdisk e p v (J p v) heJ hfJ
    refine ⟨hsJ,htJ,hiJ,?_⟩
    change π (T.symm (endDiskMap d e p v)) = endSurface d e p
    rw [hiJ,hπJ]
    exact (hpositive e p).1

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (G : Completion.Geometry d)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {B : Type} [TopologicalSpace B] (I : ModelWithCorners ℝ A B)
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace B X]
    (z : Completion.Surface d → X) (F : X → Completion.Ambient d),
    letI := G.ambientCharts
    letI := G.surfaceCharts
    let H := range (Completion.ambientEnd d)
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    ∀ D : PartialDiffeomorph I (𝓡 4) X (Completion.Ambient d) ∞,
    range z ⊆ D.source → EqOn D F D.source →
    ∀ E : Set X, IsOpen E → InjOn F E → IsLocalDiffeomorphOn I (𝓡 4) ∞ F E →
    (∀ p ∈ closedEnds d, z p ∈ E) →
    ∃ T : PartialDiffeomorph I (𝓡 4) X (Completion.Ambient d) ∞,
      T.source = (D.source ∩ (E ∪ F ⁻¹' Hᶜ)) ∪ (E ∩ F ⁻¹' interior H) ∧
      range z ⊆ T.source ∧ EqOn T F T.source ∧ T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ E, F x ∈ interior H → x ∈ T.source ∧ F x ∈ T.target ∧
        T.symm (F x) = x) ∧
      (∀ e (p : Circle × Completion.PositiveTime) (v : Model 2) (x : X),
        x ∈ E → F x = seamDiskMap d e (p.1,positiveToSeam d p.2) v →
        x ∈ T.source ∧ endDiskMap d e p v ∈ T.target ∧
        T.symm (seamDiskMap d e (p.1,positiveToSeam d p.2) v) = x ∧
        T.symm (endDiskMap d e p v) = x) ∧
      ∀ π : X → Completion.Surface d, ContMDiff I (𝓡 2) ∞ π →
        (∀ p, π (z p) = p) →
        ContMDiffOn (𝓡 4) (𝓡 2) ∞ (π ∘ T.symm) T.target ∧
        (∀ p, (π ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
        (∀ x ∈ T.source, (π ∘ T.symm) (F x) = π x) ∧
        ∀ (e : Bool) (r : ℝ) (J : (Circle × Completion.PositiveTime) → Model 2 → X),
          (∀ p v, ‖v‖ < r → J p v ∈ E ∧
            F (J p v) = seamDiskMap d e (p.1,positiveToSeam d p.2) v ∧
            π (J p v) = seamSurface d e (p.1,positiveToSeam d p.2)) →
          ∀ p v, ‖v‖ < r → J p v ∈ T.source ∧ endDiskMap d e p v ∈ T.target ∧
            T.symm (endDiskMap d e p v) = J p v ∧
            (π ∘ T.symm) (endDiskMap d e p v) = endSurface d e p := smooth_inverse_extends_along_both_open_ends

end KnotHolonomy.ProofExecution20261113.OriginalSmoothInverseExtendsAlongBothOpenEnds
