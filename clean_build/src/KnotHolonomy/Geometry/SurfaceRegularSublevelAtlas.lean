import KnotHolonomy.Geometry.SurfaceRegularLevelAtlas
import Mathlib.Geometry.Manifold.Immersion

/-! Actual native geometry of the unchanged regular sublevel subtype. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
universe u v w z
namespace KnotHolonomy.Geometry.SurfaceRegularSublevelAtlas
open SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularLevelAtlas
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

/-- The original raw subtype, with its original induced topology. -/
abbrev Sublevel (h : S → ℝ) (d : ℝ) : Type u := {q : S // h q ≤ d}

/-- Original boundary values exclude every sublevel point from original boundary. -/
def sublevelToInterior (h : S → ℝ)
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (d : ℝ) (hd : d < 1) : Sublevel h d → SurfaceInterior S := fun q =>
  ⟨q.val, (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint q.val).mpr
    (fun hb => by have he := hBoundary q.val hb; have hl := q.property; linarith)⟩

omit [IsManifold boundaryModel ∞ S] in
@[simp] theorem sublevelToInterior_val (h : S → ℝ)
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (d : ℝ) (hd : d < 1) (q : Sublevel h d) :
    (sublevelToInterior h hBoundary d hd q : S) = q.val := rfl

omit [IsManifold boundaryModel ∞ S] in
theorem sublevelToInterior_continuous (h : S → ℝ)
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (d : ℝ) (hd : d < 1) : Continuous (sublevelToInterior h hBoundary d hd) :=
  Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr continuous_subtype_val

omit [IsManifold boundaryModel ∞ S] in
theorem sublevelToInterior_isEmbedding (h : S → ℝ)
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (d : ℝ) (hd : d < 1) :
    Topology.IsEmbedding (sublevelToInterior h hBoundary d hd) := by
  apply (Topology.IsEmbedding.subtypeVal (p := boundaryModel.IsInteriorPoint)).of_comp_iff.mp
  exact Topology.IsEmbedding.subtypeVal

/-- Actual target coordinates of the unchanged interior equal original coordinates. -/
theorem interior_extended_chart_apply (p q : SurfaceInterior S) :
    extChartAt ordinaryModel p q = extChartAt boundaryModel (p : S) (q : S) := by
  simp only [extChartAt, ordinaryModel, interior_chartAt, mfld_simps, interiorChart_apply]

section ArbitrarySource
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {M : Type z} [TopologicalSpace M] [ChartedSpace H M]

/-- Genuine original-to-interior converse, at actual interior-valued points. -/
theorem interior_lift_contMDiffAt_iff_original (k : M → SurfaceInterior S) (x : M) :
    ContMDiffAt J ordinaryModel ∞ k x ↔
      ContMDiffAt J boundaryModel ∞ (fun m : M => (k m : S)) x := by
  constructor
  · intro hk
    exact interior_inclusion_contMDiff.contMDiffAt.comp x hk
  · intro hk
    apply contMDiffAt_iff.mpr
    obtain ⟨hcont,hcoord⟩ := contMDiffAt_iff.mp hk
    refine ⟨Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr hcont, ?_⟩
    simpa only [Function.comp_def, interior_extended_chart_apply] using hcoord

/-- Native smoothness into the same interior is equivalent to original smoothness. -/
theorem interior_lift_contMDiff_iff_original (k : M → SurfaceInterior S) :
    ContMDiff J ordinaryModel ∞ k ↔
      ContMDiff J boundaryModel ∞ (fun m : M => (k m : S)) := by
  constructor
  · intro hk
    exact interior_inclusion_contMDiff.comp hk
  · intro hk x
    exact (interior_lift_contMDiffAt_iff_original J k x).mpr (hk x)
end ArbitrarySource


/-- Actual signed reordering of the IFT scalar to the inward normal coordinate. -/
def coneReorder (L : (ℝ × ℝ) ≃L[ℝ] Plane) : Plane ≃L[ℝ] Plane :=
  ((L.symm.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans
      pairPlaneEquiv

@[simp] theorem pairPlaneEquiv_zero (a : ℝ × ℝ) : pairPlaneEquiv a 0 = a.1 := by
  have he := pairPlaneEquiv.symm_apply_apply a
  change ((pairPlaneEquiv a) 0, (pairPlaneEquiv a) 1) = a at he
  exact congrArg Prod.fst he

@[simp] theorem coneReorder_normal (L : (ℝ × ℝ) ≃L[ℝ] Plane) (x : Plane) :
    normalCoordinate (coneReorder L x) = -(L.symm x).2 := by
  simp only [normalCoordinate_apply,coneReorder,ContinuousLinearEquiv.trans_apply,
    pairPlaneEquiv_zero,ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.prodComm_apply,ContinuousLinearEquiv.neg_apply]
  rfl

private def planeTranslation (c : Plane) : Plane ≃ₜ Plane where
  toEquiv :=
    { toFun := fun x => x+c
      invFun := fun x => x-c
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

/-- Both actual ambient regimes; critical points strictly below d are preserved. -/
theorem exists_sublevel_ambient_within
    (h : C^∞⟮boundaryModel,S;𝓘(ℝ),ℝ⟯)
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (d : ℝ) (hd : d < 1) (hRegular : ∀ q : S, h q = d → ¬IsCritical h q)
    (q : Sublevel h d) (U : Set S) (hU : U ∈ 𝓝 q.val) :
    ∃ χ : OpenPartialHomeomorph (SurfaceInterior S) Plane,
      sublevelToInterior h hBoundary d hd q ∈ χ.source ∧
      IsOpen ((Subtype.val : SurfaceInterior S → S) '' χ.source) ∧
      ((Subtype.val : SurfaceInterior S → S) '' χ.source) ⊆ U ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target ∧
      (∀ p ∈ χ.source, h (p : S) ≤ d ↔ 0 ≤ normalCoordinate (χ p)) ∧
      ((h q.val = d ∧ χ (sublevelToInterior h hBoundary d hd q) = 0 ∧
        ∀ p ∈ χ.source, normalCoordinate (χ p) = d-h (p : S)) ∨
       (h q.val < d ∧ χ (sublevelToInterior h hBoundary d hd q) = normalVector ∧
        ∀ p ∈ χ.source, h (p : S) < d ∧ 0 < normalCoordinate (χ p))) := by
  classical
  let p := sublevelToInterior h hBoundary d hd q
  by_cases hEq : h q.val = d
  · obtain ⟨L,ψ,hpψ,hψp,hOpen,hSub,hψF,hψI,_,hScalar⟩ :=
      exists_regular_interior_rechart_within h p (hRegular q.val hEq) U hU
    let A := coneReorder L
    let χ := ψ.transHomeomorph A.toHomeomorph
    have hχF : ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source :=
      A.contDiff.contMDiff.comp_contMDiffOn hψF
    have hχI : ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target :=
      hψI.comp A.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
    have hN : ∀ r ∈ χ.source, normalCoordinate (χ r) = d-h (r : S) := by
      intro r hr
      change normalCoordinate (coneReorder L (ψ r)) = d-h (r : S)
      rw [coneReorder_normal]
      have he := hScalar r hr
      change h (r : S) = h q.val+(L.symm (ψ r)).2 at he
      rw [hEq] at he
      linarith
    refine ⟨χ,hpψ,hOpen,hSub,hχF,hχI,?_,Or.inl ⟨hEq,?_,hN⟩⟩
    · intro r hr
      rw [hN r hr]
      constructor <;> intro hn <;> linarith
    · change A (ψ p) = 0
      rw [hψp,map_zero]
  · have hLt : h q.val < d := lt_of_le_of_ne q.property hEq
    obtain ⟨U₀,hU₀U,hU₀open,hqU₀⟩ := mem_nhds_iff.mp hU
    let e := interiorChart p
    let V : Set (SurfaceInterior S) := Subtype.val ⁻¹' U₀ ∩ {r | h (r : S) < d}
    have hV : IsOpen V := (hU₀open.preimage continuous_subtype_val).inter
      (isOpen_lt (h.contMDiff.continuous.comp continuous_subtype_val) continuous_const)
    let γ := e.restrOpen V hV
    have hpγ : p ∈ γ.source := ⟨mem_chart_source HalfPlane (p : S),hqU₀,hLt⟩
    have heF : ContMDiffOn ordinaryModel ordinaryModel ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := ordinaryModel) (n := ∞) p)
    have heI : ContMDiffOn ordinaryModel ordinaryModel ∞ e.symm e.target :=
      contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := ordinaryModel) (n := ∞) p)
    let c := normalVector-e p
    let T := planeTranslation c
    let ζ := γ.transHomeomorph T
    have hζF : ContMDiffOn ordinaryModel ordinaryModel ∞ ζ ζ.source :=
      (contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
        (heF.mono (fun _ hr => hr.1))
    have hζI : ContMDiffOn ordinaryModel ordinaryModel ∞ ζ.symm ζ.target :=
      (heI.mono (fun _ hy => hy.1)).comp
        (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn (fun _ hy => hy)
    let P : Set Plane := {x | 0 < normalCoordinate x}
    have hP : IsOpen P := isOpen_lt continuous_const normalCoordinate.continuous
    let χ := (ζ.symm.restrOpen P hP).symm
    have hpχ : p ∈ χ.source := by
      refine ⟨hpγ,?_⟩
      change 0 < normalCoordinate (e p+c)
      simp [c]
    have hχF : ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source :=
      hζF.mono (fun _ hr => hr.1)
    have hχI : ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target :=
      hζI.mono (fun _ hy => hy.1)
    have hValues : ∀ r ∈ χ.source, h (r : S) < d ∧ 0 < normalCoordinate (χ r) := by
      intro r hr
      exact ⟨hr.1.2.2,hr.2⟩
    refine ⟨χ,hpχ,interior_inclusion_isOpenEmbedding.isOpenMap _ χ.open_source,?_,
      hχF,hχI,?_,Or.inr ⟨hLt,?_,hValues⟩⟩
    · rintro r ⟨rI,hr,rfl⟩
      exact hU₀U hr.1.2.1
    · intro r hr
      exact ⟨fun _ => (hValues r hr).2.le, fun _ => (hValues r hr).1.le⟩
    · change e p+c = normalVector
      simp [c]


/-- Literal cone restriction of a genuinely constructed ordinary ambient chart. -/
theorem exists_sublevel_chart_of_ambient (h : S → ℝ)
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (d : ℝ) (hd : d < 1) (q : Sublevel h d)
    (χ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (hq : sublevelToInterior h hBoundary d hd q ∈ χ.source)
    (hCone : ∀ p ∈ χ.source, h (p : S) ≤ d ↔ 0 ≤ normalCoordinate (χ p))
    (hχI : ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target) :
    ∃ η : OpenPartialHomeomorph (Sublevel h d) HalfPlane,
      q ∈ η.source ∧
      η.source = (sublevelToInterior h hBoundary d hd) ⁻¹' χ.source ∧
      η.target = boundaryModel ⁻¹' χ.target ∧
      (∀ r ∈ η.source, boundaryModel (η r) = χ (sublevelToInterior h hBoundary d hd r)) ∧
      (∀ y ∈ η.target, sublevelToInterior h hBoundary d hd (η.symm y) =
        χ.symm (boundaryModel y)) ∧
      ContMDiffOn boundaryModel ordinaryModel ∞
        (fun y : HalfPlane => sublevelToInterior h hBoundary d hd (η.symm y)) η.target := by
  classical
  let j := sublevelToInterior h hBoundary d hd
  let T : Set HalfPlane := boundaryModel ⁻¹' χ.target
  have hRange : ∀ r : Sublevel h d, j r ∈ χ.source → χ (j r) ∈ range boundaryModel := by
    intro r hr
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (hCone (j r) hr).mp r.property
  have hScalar : ∀ y ∈ T, h (χ.symm (boundaryModel y) : S) ≤ d := by
    intro y hy
    apply (hCone _ (χ.map_target hy)).mpr
    rw [χ.right_inv hy]
    exact y.property
  let inv : HalfPlane → Sublevel h d := fun y =>
    if hy : y ∈ T then ⟨(χ.symm (boundaryModel y) : S),hScalar y hy⟩ else q
  have hInv : ∀ y ∈ T, j (inv y) = χ.symm (boundaryModel y) := by
    intro y hy
    apply Subtype.ext
    simp only [inv,dite_eq_left hy]
    rfl
  have hMaps : ∀ r : Sublevel h d, j r ∈ χ.source → boundaryModel.symm (χ (j r)) ∈ T := by
    intro r hr
    change boundaryModel (boundaryModel.symm (χ (j r))) ∈ χ.target
    rw [boundaryModel.right_inv (hRange r hr)]
    exact χ.map_source hr
  have hForward : ∀ r : Sublevel h d, j r ∈ χ.source →
      boundaryModel (boundaryModel.symm (χ (j r))) = χ (j r) := by
    intro r hr
    exact boundaryModel.right_inv (hRange r hr)
  let η : OpenPartialHomeomorph (Sublevel h d) HalfPlane :=
    { toFun := fun r => boundaryModel.symm (χ (j r))
      invFun := inv
      source := j ⁻¹' χ.source
      target := T
      map_source' := hMaps
      map_target' := by
        intro y hy
        change j (inv y) ∈ χ.source
        rw [hInv y hy]
        exact χ.map_target hy
      left_inv' := by
        intro r hr
        apply Subtype.ext
        have hi := congrArg (Subtype.val : SurfaceInterior S → S) (hInv _ (hMaps r hr))
        rw [hForward r hr,χ.left_inv hr] at hi
        exact hi
      right_inv' := by
        intro y hy
        change boundaryModel.symm (χ (j (inv y))) = y
        rw [hInv y hy,χ.right_inv hy]
        exact boundaryModel.left_inv y
      open_source := χ.open_source.preimage (sublevelToInterior_continuous h hBoundary d hd)
      open_target := χ.open_target.preimage boundaryModel.continuous
      continuousOn_toFun := by
        have hv : ContinuousOn (fun r : Sublevel h d => χ (j r)) (j ⁻¹' χ.source) :=
          χ.continuousOn_toFun.comp (sublevelToInterior_continuous h hBoundary d hd).continuousOn
            (fun _ hr => hr)
        exact boundaryModel.continuous_symm.comp_continuousOn hv
      continuousOn_invFun := by
        have hBase : ContinuousOn (fun y : HalfPlane => χ.symm (boundaryModel y)) T :=
          χ.continuousOn_invFun.comp boundaryModel.continuous.continuousOn (fun _ hy => hy)
        have hv : ContinuousOn (fun y : HalfPlane => (inv y).val) T :=
          (continuous_subtype_val.comp_continuousOn hBase).congr
            (fun y hy => congrArg (Subtype.val : SurfaceInterior S → S) (hInv y hy))
        exact Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr hv }
  have hBase : ContMDiffOn boundaryModel ordinaryModel ∞
      (fun y : HalfPlane => χ.symm (boundaryModel y)) T :=
    hχI.comp boundaryModel.contMDiff.contMDiffOn (fun _ hy => hy)
  exact ⟨η,hq,rfl,rfl,hForward,hInv,hBase.congr hInv⟩

/-- All local chart data is generated from the same smooth scalar and actual IFT. -/
theorem exists_sublevel_rechart_within
    (h : C^∞⟮boundaryModel,S;𝓘(ℝ),ℝ⟯)
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (d : ℝ) (hd : d < 1) (hRegular : ∀ q : S, h q = d → ¬IsCritical h q)
    (q : Sublevel h d) (U : Set S) (hU : U ∈ 𝓝 q.val) :
    ∃ (χ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
      (η : OpenPartialHomeomorph (Sublevel h d) HalfPlane),
      sublevelToInterior h hBoundary d hd q ∈ χ.source ∧ q ∈ η.source ∧
      IsOpen ((Subtype.val : SurfaceInterior S → S) '' χ.source) ∧
      ((Subtype.val : SurfaceInterior S → S) '' χ.source) ⊆ U ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target ∧
      (∀ p ∈ χ.source, h (p : S) ≤ d ↔ 0 ≤ normalCoordinate (χ p)) ∧
      η.source = (sublevelToInterior h hBoundary d hd) ⁻¹' χ.source ∧
      η.target = boundaryModel ⁻¹' χ.target ∧
      (∀ r ∈ η.source, boundaryModel (η r) = χ (sublevelToInterior h hBoundary d hd r)) ∧
      (∀ y ∈ η.target, sublevelToInterior h hBoundary d hd (η.symm y) =
        χ.symm (boundaryModel y)) ∧
      ContMDiffOn boundaryModel ordinaryModel ∞
        (fun y : HalfPlane => sublevelToInterior h hBoundary d hd (η.symm y)) η.target ∧
      ((h q.val = d ∧ χ (sublevelToInterior h hBoundary d hd q) = 0 ∧
        ∀ p ∈ χ.source, normalCoordinate (χ p) = d-h (p : S)) ∨
       (h q.val < d ∧ χ (sublevelToInterior h hBoundary d hd q) = normalVector ∧
        ∀ p ∈ χ.source, h (p : S) < d ∧ 0 < normalCoordinate (χ p))) := by
  obtain ⟨χ,hqχ,hOpen,hSub,hχF,hχI,hCone,hCases⟩ :=
    exists_sublevel_ambient_within h hBoundary d hd hRegular q U hU
  obtain ⟨η,hqη,hSource,hTarget,hForward,hInv,hInvSmooth⟩ :=
    exists_sublevel_chart_of_ambient h hBoundary d hd q χ hqχ hCone hχI
  exact ⟨χ,η,hqχ,hqη,hOpen,hSub,hχF,hχI,hCone,hSource,hTarget,
    hForward,hInv,hInvSmooth,hCases⟩


section GeneratedAtlas
variable (h : C^∞⟮boundaryModel,S;𝓘(ℝ),ℝ⟯)
  (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
  (d : ℝ) (hd : d < 1) (hRegular : ∀ q : S, h q = d → ¬IsCritical h q)

private def sublevelAmbient (q : Sublevel h d) :
    OpenPartialHomeomorph (SurfaceInterior S) Plane :=
  Classical.choose (exists_sublevel_rechart_within h hBoundary d hd hRegular q univ Filter.univ_mem)

private def sublevelChart (q : Sublevel h d) : OpenPartialHomeomorph (Sublevel h d) HalfPlane :=
  Classical.choose (Classical.choose_spec
    (exists_sublevel_rechart_within h hBoundary d hd hRegular q univ Filter.univ_mem))

private theorem sublevel_spec (q : Sublevel h d) :
    let χ := sublevelAmbient h hBoundary d hd hRegular q
    let η := sublevelChart h hBoundary d hd hRegular q
    sublevelToInterior h hBoundary d hd q ∈ χ.source ∧ q ∈ η.source ∧
    IsOpen ((Subtype.val : SurfaceInterior S → S) '' χ.source) ∧
    ((Subtype.val : SurfaceInterior S → S) '' χ.source) ⊆ univ ∧
    ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source ∧
    ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target ∧
    (∀ p ∈ χ.source, h (p : S) ≤ d ↔ 0 ≤ normalCoordinate (χ p)) ∧
    η.source = (sublevelToInterior h hBoundary d hd) ⁻¹' χ.source ∧
    η.target = boundaryModel ⁻¹' χ.target ∧
    (∀ r ∈ η.source, boundaryModel (η r) = χ (sublevelToInterior h hBoundary d hd r)) ∧
    (∀ y ∈ η.target, sublevelToInterior h hBoundary d hd (η.symm y) =
      χ.symm (boundaryModel y)) ∧
    ContMDiffOn boundaryModel ordinaryModel ∞
      (fun y : HalfPlane => sublevelToInterior h hBoundary d hd (η.symm y)) η.target ∧
    ((h q.val = d ∧ χ (sublevelToInterior h hBoundary d hd q) = 0 ∧
      ∀ p ∈ χ.source, normalCoordinate (χ p) = d-h (p : S)) ∨
     (h q.val < d ∧ χ (sublevelToInterior h hBoundary d hd q) = normalVector ∧
      ∀ p ∈ χ.source, h (p : S) < d ∧ 0 < normalCoordinate (χ p))) :=
  Classical.choose_spec (Classical.choose_spec
    (exists_sublevel_rechart_within h hBoundary d hd hRegular q univ Filter.univ_mem))

/-- Actual generated charts on the same raw carrier and original subtype topology. -/
@[instance_reducible] def nativeSublevelChartedSpace : ChartedSpace HalfPlane (Sublevel h d) where
  atlas := range (sublevelChart h hBoundary d hd hRegular)
  chartAt := sublevelChart h hBoundary d hd hRegular
  mem_chart_source q := (sublevel_spec h hBoundary d hd hRegular q).2.1
  chart_mem_atlas q := ⟨q,rfl⟩

private theorem sublevel_transition_native (p q : Sublevel h d) :
    ContMDiffOn boundaryModel boundaryModel ∞
      ((sublevelChart h hBoundary d hd hRegular p).symm.trans
        (sublevelChart h hBoundary d hd hRegular q))
      ((sublevelChart h hBoundary d hd hRegular p).symm.trans
        (sublevelChart h hBoundary d hd hRegular q)).source := by
  let A := sublevelChart h hBoundary d hd hRegular p
  let B := sublevelChart h hBoundary d hd hRegular q
  let χ := sublevelAmbient h hBoundary d hd hRegular q
  let j := sublevelToInterior h hBoundary d hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hAI,_⟩ := sublevel_spec h hBoundary d hd hRegular p
  obtain ⟨_,_,_,_,hχF,_,_,hSource,_,hBF,_,_,_⟩ :=
    sublevel_spec h hBoundary d hd hRegular q
  have hMaps : MapsTo (fun x : HalfPlane => j (A.symm x)) (A.symm.trans B).source χ.source := by
    intro x hx
    have hb : A.symm x ∈ B.source := hx.2
    rw [hSource] at hb
    exact hb
  have hBase : ContMDiffOn boundaryModel ordinaryModel ∞
      (fun x : HalfPlane => χ (j (A.symm x))) (A.symm.trans B).source :=
    hχF.comp (hAI.mono (fun _ hx => hx.1)) hMaps
  have hRange : MapsTo (fun x : HalfPlane => χ (j (A.symm x)))
      (A.symm.trans B).source (range boundaryModel) := by
    intro x hx
    exact ⟨B (A.symm x), hBF (A.symm x) hx.2⟩
  have hModel : ContMDiffOn boundaryModel boundaryModel ∞
      (fun x : HalfPlane => boundaryModel.symm (χ (j (A.symm x)))) (A.symm.trans B).source :=
    boundaryModel.contMDiffOn_symm.comp hBase hRange
  apply hModel.congr
  intro x hx
  change B (A.symm x) = boundaryModel.symm (χ (j (A.symm x)))
  rw [←hBF (A.symm x) hx.2,boundaryModel.left_inv]

/-- All mixed overlaps genuinely generate the native manifold proposition. -/
theorem native_sublevel_isManifold :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    IsManifold boundaryModel ∞ (Sublevel h d) := by
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  apply isManifold_of_contDiffOn boundaryModel ∞ (Sublevel h d)
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let e := (sublevelChart h hBoundary d hd hRegular p).symm.trans
    (sublevelChart h hBoundary d hd hRegular q)
  have hE := sublevel_transition_native h hBoundary d hd hRegular p q
  have hE' : ContMDiffOn ordinaryModel boundaryModel ∞ (e ∘ boundaryModel.symm)
      (boundaryModel.symm ⁻¹' e.source ∩ range boundaryModel) :=
    hE.comp (boundaryModel.contMDiffOn_symm.mono (fun _ hx => hx.2)) (fun _ hx => hx.1)
  exact contMDiffOn_iff_contDiffOn.mp (boundaryModel.contMDiff.comp_contMDiffOn hE')

/-- The NEW intrinsic boundary is exactly the actual regular scalar level. -/
theorem native_sublevel_isBoundaryPoint_iff (q : Sublevel h d) :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    boundaryModel.IsBoundaryPoint q ↔ h q.val = d := by
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  let χ := sublevelAmbient h hBoundary d hd hRegular q
  let η := sublevelChart h hBoundary d hd hRegular q
  obtain ⟨_,hqη,_,_,_,_,_,_,_,hForward,_,_,hCases⟩ := sublevel_spec h hBoundary d hd hRegular q
  change boundaryModel (η q) ∈ frontier (range boundaryModel) ↔ h q.val = d
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (boundaryModel (η q)) 0 ↔ h q.val = d
  rw [hForward q hqη]
  rcases hCases with ⟨hEq,hCenter,_⟩ | ⟨hLt,hCenter,_⟩
  · simp [hCenter,hEq]
  · simp [hCenter,normalVector_apply_zero,ne_of_lt hLt]

/-- Critical points below d remain interior; only h=d creates new boundary. -/
theorem native_sublevel_isInteriorPoint_iff (q : Sublevel h d) :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    boundaryModel.IsInteriorPoint q ↔ h q.val < d := by
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  let : IsManifold boundaryModel ∞ (Sublevel h d) :=
    native_sublevel_isManifold h hBoundary d hd hRegular
  rw [boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint,
    native_sublevel_isBoundaryPoint_iff h hBoundary d hd hRegular]
  exact ⟨fun hne => lt_of_le_of_ne q.property hne,fun hlt => ne_of_lt hlt⟩

/-- Actual maximal charts and FULL target identity give the Unit-complement immersion. -/
theorem native_sublevel_inclusion_isImmersion :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    IsImmersionOfComplement Unit boundaryModel ordinaryModel ∞
      (sublevelToInterior h hBoundary d hd) := by
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  let : IsManifold boundaryModel ∞ (Sublevel h d) :=
    native_sublevel_isManifold h hBoundary d hd hRegular
  intro q
  let χ := sublevelAmbient h hBoundary d hd hRegular q
  let η := sublevelChart h hBoundary d hd hRegular q
  let j := sublevelToInterior h hBoundary d hd
  obtain ⟨hqχ,hqη,_,_,hχF,hχI,_,_,hTarget,_,hInv,_,_⟩ :=
    sublevel_spec h hBoundary d hd hRegular q
  have hηM : η ∈ IsManifold.maximalAtlas boundaryModel ∞ (Sublevel h d) :=
    IsManifold.chart_mem_maximalAtlas q
  have hχM : χ ∈ IsManifold.maximalAtlas ordinaryModel ∞ (SurfaceInterior S) :=
    χ.mem_maximalAtlas_of_contMDiffOn hχF hχI
  apply IsImmersionAtOfComplement.mk_of_continuousAt
    (sublevelToInterior_continuous h hBoundary d hd).continuousAt
    (ContinuousLinearEquiv.prodUnique ℝ Plane Unit) η χ hqη hqχ hηM hχM
  intro x hx
  have hxFull : boundaryModel.symm x ∈ η.target ∧ x ∈ range boundaryModel := by
    simpa only [mfld_simps,and_comm] using hx
  have hxχ : x ∈ χ.target := by
    have ht := hxFull.1
    rw [hTarget] at ht
    change boundaryModel (boundaryModel.symm x) ∈ χ.target at ht
    rwa [boundaryModel.right_inv hxFull.2] at ht
  change χ (j (η.symm (boundaryModel.symm x))) = x
  have hi : j (η.symm (boundaryModel.symm x)) = χ.symm (boundaryModel (boundaryModel.symm x)) :=
    hInv _ hxFull.1
  rw [hi,boundaryModel.right_inv hxFull.2,χ.right_inv hxχ]

/-- Genuine native smoothness of the SAME original-interior inclusion. -/
theorem native_sublevel_inclusion_contMDiff :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    ContMDiff boundaryModel ordinaryModel ∞ (sublevelToInterior h hBoundary d hd) := by
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  exact (native_sublevel_inclusion_isImmersion h hBoundary d hd hRegular).contMDiff

/-- Native smoothness into the unchanged original surface. -/
theorem native_sublevel_original_inclusion_contMDiff :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    ContMDiff boundaryModel boundaryModel ∞ (Subtype.val : Sublevel h d → S) := by
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  exact interior_inclusion_contMDiff.comp
    (native_sublevel_inclusion_contMDiff h hBoundary d hd hRegular)

section NativeLift
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {M : Type z} [TopologicalSpace M] [ChartedSpace H M]

/-- The actual complementary immersion supplies the native interior lifting criterion. -/
theorem native_sublevel_lift_contMDiff_iff_interior (k : M → Sublevel h d) :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    ContMDiff J boundaryModel ∞ k ↔ Continuous k ∧
      ContMDiff J ordinaryModel ∞ (fun x : M => sublevelToInterior h hBoundary d hd (k x)) := by
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  exact ContMDiff.iff_comp_isImmersionOfComplement
    (native_sublevel_inclusion_isImmersion h hBoundary d hd hRegular)

/-- ORIGINAL smooth coevaluation suffices; subtype continuity is actually derived. -/
theorem native_sublevel_lift_contMDiff_iff_original (k : M → Sublevel h d) :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    ContMDiff J boundaryModel ∞ k ↔
      ContMDiff J boundaryModel ∞ (fun x : M => (k x : S)) := by
  let := nativeSublevelChartedSpace h hBoundary d hd hRegular
  constructor
  · intro hk
    exact (native_sublevel_original_inclusion_contMDiff h hBoundary d hd hRegular).comp hk
  · intro hk
    apply (native_sublevel_lift_contMDiff_iff_interior h hBoundary d hd hRegular J k).mpr
    refine ⟨Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr hk.continuous,?_⟩
    exact (interior_lift_contMDiff_iff_original J
      (fun x : M => sublevelToInterior h hBoundary d hd (k x))).mpr hk
end NativeLift

end GeneratedAtlas


omit [IsManifold boundaryModel ∞ S] in
/-- Closedness of the actual raw scalar sublevel, without regularity hypotheses. -/
theorem sublevel_isClosed (h : C^∞⟮boundaryModel,S;𝓘(ℝ),ℝ⟯) (d : ℝ) :
    IsClosed {q : S | h q ≤ d} := isClosed_le h.contMDiff.continuous continuous_const

omit [IsManifold boundaryModel ∞ S] in
/-- Compactness follows in the original carrier, not in its open intrinsic interior. -/
theorem sublevel_isCompact [CompactSpace S]
    (h : C^∞⟮boundaryModel,S;𝓘(ℝ),ℝ⟯) (d : ℝ) :
    IsCompact {q : S | h q ≤ d} := (sublevel_isClosed h d).isCompact

end KnotHolonomy.Geometry.SurfaceRegularSublevelAtlas
