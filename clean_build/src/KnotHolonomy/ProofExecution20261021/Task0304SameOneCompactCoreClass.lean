import KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPagePositiveAtlas
import KnotHolonomy.ProofExecution20261021.Task0304ActualFinitePositiveChartFundamentalClass
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Regular
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
universe u
open Set Function Module IsManifold
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Topology Manifold ContDiff
open KnotHolonomy.Unknotting KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

open private PositiveAtlasConclusion actual_positive_atlas_from_coorientation
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPagePositiveAtlas

namespace KnotHolonomy.ProofExecution20261021.Task0304SameOneCompactCoreClass

/-! Mutable SOURCE DRAFT. No native elaboration, strict verification, independent
review or canonical adoption is claimed. M798 current-branch parent availability
is checked separately by Root. No successful parent is edited or recompiled. -/

private theorem maximalChartMDiff
    {W : Type u} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W]
    (d : OpenPartialHomeomorph W (EuclideanHalfSpace 3))
    (hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W) :
    d.MDifferentiable (𝓡∂ 3) (𝓡∂ 3) := by
  have hd1 : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) 1 W :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hd
  constructor
  · intro z hz
    exact (mdifferentiableAt_of_mem_maximalAtlas hd1 hz).mdifferentiableWithinAt
  · intro z hz
    exact (mdifferentiableAt_symm_of_mem_maximalAtlas hd1 hz).mdifferentiableWithinAt

private theorem maximal_chart_mem_interior_extend_target
    {W : Type u} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W]
    (d : OpenPartialHomeomorph W (EuclideanHalfSpace 3))
    (hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W)
    {x : W} (hx : x ∈ d.source)
    (hInt : x ∈ ModelWithCorners.interior (I := (𝓡∂ 3)) W) :
    d.extend (𝓡∂ 3) x ∈ interior (d.extend (𝓡∂ 3)).target := by
  have hd1 : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) 1 W :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hd
  have hmd : d.MDifferentiable (𝓡∂ 3) (𝓡∂ 3) := by
    constructor
    · intro z hz
      exact (mdifferentiableAt_of_mem_maximalAtlas hd1 hz).mdifferentiableWithinAt
    · intro z hz
      exact (mdifferentiableAt_symm_of_mem_maximalAtlas hd1 hz).mdifferentiableWithinAt
  have hModel := (hmd.mdifferentiableAt hx).isInteriorPoint_of_surjective_mfderiv
    (hmd.mfderiv_surjective hx) hInt
  change (𝓡∂ 3) (d x) ∈ interior (Set.range (𝓡∂ 3)) at hModel
  exact d.mem_interior_extend_target (d.map_source hx) hModel

private def interiorOrdinaryChart
    {W : Type u} [TopologicalSpace W]
    (d : OpenPartialHomeomorph W (EuclideanHalfSpace 3)) :
    OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 3)) where
  toPartialEquiv :=
    { toFun := d.extend (𝓡∂ 3)
      invFun := (d.extend (𝓡∂ 3)).symm
      source := d.source ∩
        (d.extend (𝓡∂ 3)) ⁻¹' interior (d.extend (𝓡∂ 3)).target
      target := interior (d.extend (𝓡∂ 3)).target
      map_source' := by
        intro z hz
        exact hz.2
      map_target' := by
        intro z hz
        have hzt := interior_subset hz
        refine ⟨?_, ?_⟩
        · simpa only [d.extend_source] using (d.extend (𝓡∂ 3)).map_target hzt
        · simpa only [Set.mem_preimage, (d.extend (𝓡∂ 3)).right_inv hzt] using hz
      left_inv' := by
        intro z hz
        exact d.extend_left_inv hz.1
      right_inv' := by
        intro z hz
        exact (d.extend (𝓡∂ 3)).right_inv (interior_subset hz) }
  continuousOn_toFun := by
    have h := d.continuousOn_extend (I := (𝓡∂ 3))
    rw [d.extend_source] at h
    exact h.mono Set.inter_subset_left
  continuousOn_invFun :=
    d.continuousOn_extend_symm.mono interior_subset
  open_source := by
    have h := d.continuousOn_extend (I := (𝓡∂ 3))
    rw [d.extend_source] at h
    exact h.isOpen_inter_preimage d.open_source isOpen_interior
  open_target := isOpen_interior

private def interiorULiftChart
    {W : Type u} [TopologicalSpace W]
    (d : OpenPartialHomeomorph W (EuclideanHalfSpace 3)) :
    OpenPartialHomeomorph W (ULift.{u} (EuclideanSpace ℝ (Fin 3))) :=
  (interiorOrdinaryChart d).trans
    (Homeomorph.ulift.symm.toOpenPartialHomeomorph)

private theorem memInteriorULiftChartSource
    {W : Type u} [TopologicalSpace W]
    (d : OpenPartialHomeomorph W (EuclideanHalfSpace 3)) {x : W} :
    x ∈ (interiorULiftChart d).source ↔
      x ∈ d.source ∧ d.extend (𝓡∂ 3) x ∈
        interior (d.extend (𝓡∂ 3)).target := by
  simp [interiorULiftChart, OpenPartialHomeomorph.trans_source, interiorOrdinaryChart]

/-- The ordinary transition and the extended coordinate change have identical
full functions; only their source and target sets have been restricted. -/
private theorem interiorULiftChartTransitionPositive
    {W : Type u} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W]
    (d1 d2 : OpenPartialHomeomorph W (EuclideanHalfSpace 3))
    (hd1 : d1 ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W)
    (hd2 : d2 ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W)
    (hpos : ∀ y ∈ (d1.symm.trans d2).source,
      0 < LinearMap.det (mfderiv (𝓡∂ 3) (𝓡∂ 3)
        (d1.symm.trans d2) y).toLinearMap)
    {x : W} (hx : x ∈ (interiorULiftChart d1).source)
    (hx' : x ∈ (interiorULiftChart d2).source) :
    let t := (interiorULiftChart d1).symm.trans (interiorULiftChart d2)
    let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun a => (t (ULift.up a)).down
    ContDiffAt ℝ 1 F ((interiorULiftChart d1 x).down) ∧
      0 < LinearMap.det
        (fderiv ℝ F ((interiorULiftChart d1 x).down)).toLinearMap := by
  have hx1 := (memInteriorULiftChartSource d1).mp hx
  have hx2 := (memInteriorULiftChartSource d2).mp hx'
  let I := (𝓡∂ 3)
  let t := d1.symm.trans d2
  have hRangeInt : d1.extend I x ∈ interior (Set.range I) :=
    d1.interior_extend_target_subset_interior_range hx1.2
  have hRange : Set.range I ∈ 𝓝 (d1.extend I x) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hRangeInt) interior_subset
  have hSmooth : ContDiffAt ℝ ∞ (I.extendCoordChange d1 d2) (d1.extend I x) :=
    (I.contDiffWithinAt_extendCoordChange' hd1 hd2 hx1.1 hx2.1).contDiffAt hRange
  have hty : d1 x ∈ t.source := by
    change d1 x ∈ d1.target ∧ d1.symm (d1 x) ∈ d2.source
    exact ⟨d1.map_source hx1.1, (d1.left_inv hx1.1).symm ▸ hx2.1⟩
  have htMD : MDifferentiableAt I I t (d1 x) :=
    ((maximalChartMDiff d1 hd1).symm.trans (maximalChartMDiff d2 hd2)).mdifferentiableAt hty
  have hDeriv : mfderiv I I t (d1 x) =
      fderiv ℝ (I.extendCoordChange d1 d2) (d1.extend I x) := by
    rw [htMD.mfderiv_abuse]
    change fderivWithin ℝ (I.extendCoordChange d1 d2) (Set.range I)
      (d1.extend I x) = _
    exact fderivWithin_of_mem_nhds hRange
  change ContDiffAt ℝ 1 (I.extendCoordChange d1 d2) (d1.extend I x) ∧
    0 < LinearMap.det
      (fderiv ℝ (I.extendCoordChange d1 d2) (d1.extend I x)).toLinearMap
  refine ⟨hSmooth.of_le (by simp), ?_⟩
  have hp := hpos (d1 x) hty
  change 0 < LinearMap.det (mfderiv I I t (d1 x)).toLinearMap at hp
  rwa [hDeriv] at hp

private theorem finite_compact_positive_chart_geometry
    {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (K : Set X) (hK : IsCompact K)
    (d : K → OpenPartialHomeomorph X
      (ULift.{u} (EuclideanSpace ℝ (Fin 3))))
    (hd : ∀ x : K, x.val ∈ (d x).source)
    (hpos : ∀ (x y : K) (z : X), z ∈ K →
      z ∈ (d x).source → z ∈ (d y).source →
      let t : OpenPartialHomeomorph
          (ULift.{u} (EuclideanSpace ℝ (Fin 3)))
          (ULift.{u} (EuclideanSpace ℝ (Fin 3))) :=
        (d x).symm.trans (d y)
      let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
        fun a => (t (ULift.up a)).down
      ContDiffAt ℝ 1 F ((d x z).down) ∧
        0 < LinearMap.det (fderiv ℝ F ((d x z).down)).toLinearMap) :
    let E := EuclideanSpace ℝ (Fin 3)
    let Y : Type u := ULift.{u} E
    ∃ (n : ℕ) (Ki : Fin n → Set X)
        (ei : Fin n → OpenPartialHomeomorph X Y)
        (ci : Fin n → E) (ri : Fin n → ℝ),
      (⋃ i, Ki i) = K ∧
      (∀ i, IsCompact (Ki i)) ∧
      (∀ i, Ki i ⊆ (ei i).source) ∧
      (∀ i, 0 < ri i) ∧
      (∀ i, (ei i) '' Ki i ⊆
        (ULift.down : Y → E) ⁻¹' Metric.ball (ci i) (ri i)) ∧
      (∀ i, (ULift.down : Y → E) ⁻¹' Metric.ball (ci i) (ri i) ⊆
        (ei i).target) ∧
      (∀ (i j : Fin n) (z : X), z ∈ Ki i → z ∈ Ki j →
        let t : OpenPartialHomeomorph Y Y := (ei i).symm.trans (ei j)
        let F : E → E := fun a => (t (ULift.up a)).down
        ContDiffAt ℝ 1 F ((ei i z).down) ∧
          0 < LinearMap.det (fderiv ℝ F ((ei i z).down)).toLinearMap) := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  let Y : Type u := ULift.{u} E
  let c : K → E := fun x => (d x x.val).down
  have hball : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      (ULift.down : Y → E) ⁻¹' Metric.ball (c x) r ⊆ (d x).target := by
    intro x
    have hopen : IsOpen ((ULift.up : E → Y) ⁻¹' (d x).target) :=
      (d x).open_target.preimage continuous_uliftUp
    have hcenter : c x ∈ (ULift.up : E → Y) ⁻¹' (d x).target := by
      simpa [c] using (d x).map_source (hd x)
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp hopen (c x) hcenter
    refine ⟨r, hr, ?_⟩
    intro y hy
    have hy' : (ULift.up y.down : Y) ∈ (d x).target := hrt hy
    simpa using hy'
  choose r hr hrt using hball
  let U : K → Set X := fun x =>
    (d x).source ∩ (d x) ⁻¹'
      ((ULift.down : Y → E) ⁻¹' Metric.ball (c x) (r x))
  have hUo : ∀ x : K, IsOpen (U x) := by
    intro x
    exact (d x).isOpen_inter_preimage
      (Metric.isOpen_ball.preimage continuous_uliftDown)
  have hxU : ∀ x : K, x.val ∈ U x := by
    intro x
    refine ⟨hd x, ?_⟩
    change (d x x.val).down ∈ Metric.ball (c x) (r x)
    simpa only [c] using Metric.mem_ball_self (hr x)
  choose L hLc hxL hLU using fun x : K =>
    exists_compact_subset (hUo x) (hxU x)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : K => interior (L x)) (fun _ => isOpen_interior)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hxL ⟨z, hz⟩⟩)
  let a : Fin t.card → K := fun i => (t.equivFin.symm i).val
  have hunion : (⋃ i : Fin t.card, K ∩ L (a i)) = K := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz
      exact hzi.1
    · intro hz
      obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (ht hz)
      refine Set.mem_iUnion_of_mem (t.equivFin ⟨x, hxt⟩) ?_
      simpa [a] using
        (show z ∈ K ∩ L x from ⟨hz, interior_subset hzx⟩)
  refine ⟨t.card, (fun i => K ∩ L (a i)), (fun i => d (a i)),
    (fun i => c (a i)), (fun i => r (a i)), hunion, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hK.inter_right ((hLc (a i)).isClosed)
  · intro i z hz
    exact (hLU (a i) hz.2).1
  · intro i
    exact hr (a i)
  · intro i y hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hLU (a i) hz.2).2
  · intro i
    exact hrt (a i)
  · intro i j z hzi hzj
    exact hpos (a i) (a j) z hzi.1
      ((hLU (a i) hzi.2).1) ((hLU (a j) hzj.2).1)


/-- The exact compact core of the already selected SAME halfspace manifold has
finite positive ordinary-coordinate geometry and an actual relative H3 class
whose germ is nonzero at every point of that core. No connectedness is used. -/
theorem same_one_compact_interior_positive_chart_class :
∀ {W0 : Type u} [TopologicalSpace W0] [T2Space W0]
    [ChartedSpace (EuclideanHalfSpace 3) W0]
    [IsManifold (𝓡∂ 3) ∞ W0]
    (e : (Plane × Plane) ≃L[ℝ] E4)
    (incl0 : W0 → E4)
    (hIncl : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl0)
    (hRank : ∀ z : W0, Function.Injective
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z))
    (alpha0 : W0 → (E4 →L[ℝ] ℝ))
    (hAlpha : Continuous alpha0) (hAlphaNZ : ∀ z : W0, alpha0 z ≠ 0)
    (hAnn : ∀ z : W0, (alpha0 z).comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z) = 0)
    (K : Set W0) (hK : IsCompact K)
    (hKInterior : K ⊆ ModelWithCorners.interior («I» := (𝓡∂ 3)) W0),
  let E := EuclideanSpace ℝ (Fin 3)
  let Y : Type u := ULift.{u} E
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let PX : Set W0 → SSetPair.{u} := fun S => actualSingularPair W0 Sᶜ
  let HX : Set W0 → ModuleCat.{u} ℚ := fun S =>
    ((PX S).chainComplex (C := ModuleCat.{u} ℚ) R).homology (C := ModuleCat.{u} ℚ) 3
  ∃ (n : ℕ) (Ki : Fin n → Set W0)
      (ei : Fin n → OpenPartialHomeomorph W0 Y)
      (ci : Fin n → E) (ri : Fin n → ℝ),
    (⋃ i, Ki i) = K ∧
    (∀ i, IsCompact (Ki i)) ∧
    (∀ i, Ki i ⊆ (ei i).source) ∧
    (∀ i, 0 < ri i) ∧
    (∀ i, (ei i) '' Ki i ⊆ (ULift.down : Y → E) ⁻¹' Metric.ball (ci i) (ri i)) ∧
    (∀ i, (ULift.down : Y → E) ⁻¹' Metric.ball (ci i) (ri i) ⊆ (ei i).target) ∧
    (∀ (i j : Fin n) (x : W0), x ∈ Ki i → x ∈ Ki j →
      let t : OpenPartialHomeomorph Y Y := (ei i).symm.trans (ei j)
      let F : E → E := fun z => (t (ULift.up z)).down
      ContDiffAt ℝ 1 F ((ei i x).down) ∧
        0 < LinearMap.det (fderiv ℝ F ((ei i x).down)).toLinearMap) ∧
    ∃ rX : ∀ (A B : Set W0), A ⊆ B →
        ((PX B).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
          (PX A).chainComplex (C := ModuleCat.{u} ℚ) R),
      (∀ (A B : Set W0) (hAB : A ⊆ B),
        (PX B).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rX A B hAB =
          (PX A).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
      let res : {A B : Set W0} → A ⊆ B → HX B →ₗ[ℚ] HX A :=
        fun {A B} hAB => (HomologicalComplex.homologyMap (rX A B hAB) 3).hom
      ∃ eta : HX K, ∀ (x : W0) (hx : x ∈ K),
        res (Set.singleton_subset_iff.mpr hx) eta ≠ 0 := by
  classical
  intro W0 _ _ _ _ e incl0 hIncl hRank alpha0 hAlpha hAlphaNZ hAnn K hK hKInterior
  dsimp only
  obtain ⟨D, hD, hCover, hPositive, _hFrames⟩ :=
    actual_positive_atlas_from_coorientation e incl0 hIncl hRank
      alpha0 hAlpha hAlphaNZ hAnn
  choose d hd hdx using fun x : K => hCover x.val
  let dE : K → OpenPartialHomeomorph W0
      (ULift.{u} (EuclideanSpace ℝ (Fin 3))) :=
    fun x => interiorULiftChart (d x)
  have hdE : ∀ x : K, x.val ∈ (dE x).source := by
    intro x
    apply (memInteriorULiftChartSource (d x)).mpr
    exact ⟨hdx x, maximal_chart_mem_interior_extend_target (d x) (hD (hd x))
      (hdx x) (hKInterior x.property)⟩
  have hDEPositive : ∀ (a b : K) (x : W0), x ∈ K →
      x ∈ (dE a).source → x ∈ (dE b).source →
      let t := (dE a).symm.trans (dE b)
      let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
        fun z => (t (ULift.up z)).down
      ContDiffAt ℝ 1 F ((dE a x).down) ∧
        0 < LinearMap.det (fderiv ℝ F ((dE a x).down)).toLinearMap := by
    intro a b x _hx hxA hxB
    exact interiorULiftChartTransitionPositive (d a) (d b)
      (hD (hd a)) (hD (hd b)) (hPositive (d a) (hd a) (d b) (hd b)) hxA hxB
  letI : LocallyCompactSpace (EuclideanHalfSpace 3) := (𝓡∂ 3).locallyCompactSpace
  letI : LocallyCompactSpace W0 :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) W0
  obtain ⟨n, Ki, ei, ci, ri, hUnion, hKi, hSource, hRadius, hImage, hTarget, hTransition⟩ :=
    finite_compact_positive_chart_geometry K hK dE hdE hDEPositive
  subst K
  obtain ⟨g0, _hg0, _hSpan0, T, _hT, _hT3, hNZ, _hSpan, _hAction, hGlue⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualFinitePositiveChartFundamentalClass.actual_finite_positive_chart_fundamental_class.{u}
  obtain ⟨rX, hrX, hFinite⟩ := hGlue W0
  obtain ⟨eta, hEta, _hConnectedSpan⟩ :=
    hFinite n Ki ei ci ri hKi hSource hRadius hImage hTarget hTransition
  refine ⟨n, Ki, ei, ci, ri, rfl, hKi, hSource, hRadius, hImage, hTarget,
    hTransition, rX, hrX, eta, ?_⟩
  intro x hx
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨packet, hPacket, _hEveryPacket⟩ := hEta i x hxi
  intro hZero
  apply hNZ (ei i x)
  rw [← hPacket, hZero]
  change packet.chi.hom.hom
    (0 : KnotHolonomy.ProofExecution20261021.Task0304ActualChartPointTransitionCoherence.PointH3 W0 x) = 0
  exact packet.chi.hom.hom.map_zero

end KnotHolonomy.ProofExecution20261021.Task0304SameOneCompactCoreClass
