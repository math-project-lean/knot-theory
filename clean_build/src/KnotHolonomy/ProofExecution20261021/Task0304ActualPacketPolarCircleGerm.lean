import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCoherentPolarComparison
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-!
SOURCE ONLY: actual original-packet continuous polar-circle germ producer.
M402 is consumed once and every original20326/anchor/outer witness is retained.
Actual public P.facts supplies the internal CompactSpace instance; actual
P.iSigma supplies range(iSigma) subset P.K. The fixed M404 private fragment is
embedded without body changes and all its premises are discharged below.
The compact ambient inner carrier is not a compact support assertion on the
punctured complement; no boundedness of B/Djoint near the deleted axis is used.
Gpolar and PsiPolar are continuous global maps, with a literal G-to-Gpolar
homotopy and exact SAME phi/psi on all radii below epsilonTube/4.
No smoothness/regular-fibre/zero-axis extension/unit-ball/W/Gauss/core claim.
No native/printer/probe/registration has been run for this draft.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketPolarCircleGerm

open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket
open Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement
open Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle
open Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization
open Task0304ActualPacketCircleMeridianMap
open Task0304ActualSameCirclePatchLog
open Task0304ActualCutoffCircleHomotopy
open Task0304ActualPacketNormalPlanes
open Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart
open Task0304ActualSmoothNormalProjector

open scoped BigOperators
open Task0304ActualPacketSmoothNormalFrame

open Task0304ActualPacketCoherentPolarComparison

-- Exact embedded fixed M404 private source body.
private abbrev literalNormalDisk
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (ε : ℝ) : Type u :=
  {z : normalTotalSpace X i // ‖z.val.2‖ < ε}

/-- Actual ambient addition, with no independently supplied image map. -/
private def normalTubeAddition
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) : X × SphereChart.E4 → SphereChart.E4 :=
  fun z => i z.1 + z.2

/-- Literal inner normal vectors over the same X and i. -/
private def innerNormalVectors
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (ε : ℝ) : Set (X × SphereChart.E4) :=
  {z | z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ ≤ ε / 2}

/-- The actual compact-carrier candidate is constructed, rather than assumed. -/
private def innerNormalCarrier
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (ε : ℝ) : Set SphereChart.E4 :=
  normalTubeAddition X i '' innerNormalVectors X i ε

/-- Actual normal membership is closed when identified with the actual projector fixed points. -/
private theorem actualNormalRelation_isClosed
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4)
    (Pn : X → SphereChart.E4 →L[ℝ] SphereChart.E4) (hPn : Continuous Pn)
    (hfixed : ∀ (p : X) (v : SphereChart.E4),
      v ∈ normalPlane X i p ↔ Pn p v = v) :
    IsClosed {z : X × SphereChart.E4 | z.2 ∈ normalPlane X i z.1} := by
  have hsets : {z : X × SphereChart.E4 | z.2 ∈ normalPlane X i z.1} =
      {z : X × SphereChart.E4 | Pn z.1 z.2 = z.2} := by
    ext z
    exact hfixed z.1 z.2
  rw [hsets]
  exact isClosed_eq ((hPn.comp continuous_fst).clm_apply continuous_snd) continuous_snd

private theorem innerNormalVectors_isClosed
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4)
    (Pn : X → SphereChart.E4 →L[ℝ] SphereChart.E4) (hPn : Continuous Pn)
    (hfixed : ∀ (p : X) (v : SphereChart.E4),
      v ∈ normalPlane X i p ↔ Pn p v = v) (ε : ℝ) :
    IsClosed (innerNormalVectors X i ε) := by
  have hrel := actualNormalRelation_isClosed X i Pn hPn hfixed
  have hbound : IsClosed {z : X × SphereChart.E4 | ‖z.2‖ ≤ ε / 2} :=
    isClosed_le continuous_snd.norm continuous_const
  exact hrel.inter hbound

/-- Compactness of X times the closed ambient ball suffices; X need not be Hausdorff. -/
private theorem innerNormalVectors_isCompact
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X] [CompactSpace X]
    (i : X → SphereChart.E4)
    (Pn : X → SphereChart.E4 →L[ℝ] SphereChart.E4) (hPn : Continuous Pn)
    (hfixed : ∀ (p : X) (v : SphereChart.E4),
      v ∈ normalPlane X i p ↔ Pn p v = v) (ε : ℝ) :
    IsCompact (innerNormalVectors X i ε) := by
  have hclosed := innerNormalVectors_isClosed X i Pn hPn hfixed ε
  have hsubset : innerNormalVectors X i ε ⊆
      (Set.univ : Set X) ×ˢ Metric.closedBall (0 : SphereChart.E4) (ε / 2) := by
    intro z hz
    exact ⟨Set.mem_univ z.1,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2⟩
  exact ((isCompact_univ : IsCompact (Set.univ : Set X)).prod
    (isCompact_closedBall (0 : SphereChart.E4) (ε / 2))).of_isClosed_subset
      hclosed hsubset

private theorem innerNormalCarrier_isCompact
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X] [CompactSpace X]
    (i : X → SphereChart.E4) (hi : Continuous i)
    (Pn : X → SphereChart.E4 →L[ℝ] SphereChart.E4) (hPn : Continuous Pn)
    (hfixed : ∀ (p : X) (v : SphereChart.E4),
      v ∈ normalPlane X i p ↔ Pn p v = v) (ε : ℝ) :
    IsCompact (innerNormalCarrier X i ε) := by
  have hsource := innerNormalVectors_isCompact X i Pn hPn hfixed ε
  have hT : Continuous (normalTubeAddition X i) :=
    (hi.comp continuous_fst).add continuous_snd
  exact hsource.image hT

/-- Only the ambient E4 Hausdorff property is used to turn compactness into closedness. -/
private theorem innerNormalCarrier_isClosed
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X] [CompactSpace X]
    (i : X → SphereChart.E4) (hi : Continuous i)
    (Pn : X → SphereChart.E4 →L[ℝ] SphereChart.E4) (hPn : Continuous Pn)
    (hfixed : ∀ (p : X) (v : SphereChart.E4),
      v ∈ normalPlane X i p ↔ Pn p v = v) (ε : ℝ) :
    IsClosed (innerNormalCarrier X i ε) :=
  (innerNormalCarrier_isCompact X i hi Pn hPn hfixed ε).isClosed

/-- Actual H-forward formula places every constructed inner-carrier point in U. -/
private theorem innerNormalCarrier_subset_tube
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (ε : ℝ) (hε : 0 < ε)
    (U : Set SphereChart.E4) (H : literalNormalDisk X i ε ≃ₜ U)
    (hH : ∀ z : literalNormalDisk X i ε,
      (H z : SphereChart.E4) = i z.val.val.1 + z.val.val.2) :
    innerNormalCarrier X i ε ⊆ U := by
  intro y hy
  rcases hy with ⟨z, hz, rfl⟩
  have hhalf : ε / 2 < ε := by linarith
  have hzsmall : ‖z.2‖ < ε := lt_of_le_of_lt hz.2 hhalf
  let n : normalTotalSpace X i := ⟨z, hz.1⟩
  let d : literalNormalDisk X i ε := ⟨n, hzsmall⟩
  have hh : (H d : SphereChart.E4) = normalTubeAddition X i z := hH d
  rw [← hh]
  exact (H d).property

/-- Compact/closed/inside-U carrier, with all literal geometric inputs retained. -/
private theorem innerNormalCarrier_compact_closed_subset
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X] [CompactSpace X]
    (i : X → SphereChart.E4) (hi : Continuous i)
    (Pn : X → SphereChart.E4 →L[ℝ] SphereChart.E4) (hPn : Continuous Pn)
    (hfixed : ∀ (p : X) (v : SphereChart.E4),
      v ∈ normalPlane X i p ↔ Pn p v = v)
    (ε : ℝ) (hε : 0 < ε) (U : Set SphereChart.E4)
    (H : literalNormalDisk X i ε ≃ₜ U)
    (hH : ∀ z : literalNormalDisk X i ε,
      (H z : SphereChart.E4) = i z.val.val.1 + z.val.val.2) :
    IsCompact (innerNormalCarrier X i ε) ∧
      IsClosed (innerNormalCarrier X i ε) ∧ innerNormalCarrier X i ε ⊆ U := by
  exact ⟨innerNormalCarrier_isCompact X i hi Pn hPn hfixed ε,
    innerNormalCarrier_isClosed X i hi Pn hPn hfixed ε,
    innerNormalCarrier_subset_tube X i ε hε U H hH⟩


private def radialCutoff (ε r : ℝ) : ℝ :=
  max 0 (min 1 ((ε / 2 - r) / (ε / 4)))

/-- Continuity is only in r with ε fixed, including ε = 0. -/
private theorem continuous_radialCutoff (ε : ℝ) :
    Continuous (radialCutoff ε) := by
  unfold radialCutoff
  exact continuous_const.max
    (continuous_const.min ((continuous_const.sub continuous_id).div_const (ε / 4)))

private theorem radialCutoff_eq_one
    (ε r : ℝ) (hε : 0 < ε) (hr : r ≤ ε / 4) :
    radialCutoff ε r = 1 := by
  have hQuarter : 0 < ε / 4 := by nlinarith
  have hRatio : (1 : ℝ) ≤ (ε / 2 - r) / (ε / 4) :=
    (le_div_iff₀ hQuarter).2 (by nlinarith)
  unfold radialCutoff
  rw [min_eq_left hRatio]
  exact max_eq_right (by norm_num)

private theorem radialCutoff_eq_zero
    (ε r : ℝ) (hε : 0 < ε) (hr : ε / 2 ≤ r) :
    radialCutoff ε r = 0 := by
  have hQuarter : 0 < ε / 4 := by nlinarith
  have hRatio : (ε / 2 - r) / (ε / 4) ≤ 0 :=
    (div_le_iff₀ hQuarter).2 (by nlinarith)
  unfold radialCutoff
  exact max_eq_left ((min_le_right _ _).trans hRatio)

/-- Clamp bounds hold for every real ε and r. -/
private theorem radialCutoff_bounds (ε r : ℝ) :
    0 ≤ radialCutoff ε r ∧ radialCutoff ε r ≤ 1 := by
  unfold radialCutoff
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩


private theorem glue_open_subtype_real_maps
    {Z : Type u} [TopologicalSpace Z]
    (U V : Set Z) (hU : IsOpen U) (hV : IsOpen V)
    (hCover : ∀ x : Z, x ∈ U ∨ x ∈ V)
    (f : C(U,ℝ)) (g : C(V,ℝ))
    (hAgree : ∀ (x : Z) (hxU : x ∈ U) (hxV : x ∈ V),
      f ⟨x,hxU⟩ = g ⟨x,hxV⟩) :
    ∃ B : C(Z,ℝ),
      (∀ x : U, B x.val = f x) ∧
      (∀ x : V, B x.val = g x) := by
  classical
  let b : Z → ℝ := fun x =>
    if hxU : x ∈ U then f ⟨x,hxU⟩
    else g ⟨x,(hCover x).resolve_left hxU⟩
  have hbU (x : U) : b x.val = f x := by
    simp only [b, dif_pos x.property]
  have hbV (x : V) : b x.val = g x := by
    by_cases hxU : x.val ∈ U
    · simp only [b, dif_pos hxU]
      exact hAgree x.val hxU x.property
    · simp only [b, dif_neg hxU]
  have hbUcont : ContinuousOn b U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : U => b x.val)
    have heq : (fun x : U => b x.val) = (f : U → ℝ) := funext hbU
    rw [heq]
    exact f.continuous
  have hbVcont : ContinuousOn b V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : V => b x.val)
    have heq : (fun x : V => b x.val) = (g : V → ℝ) := funext hbV
    rw [heq]
    exact g.continuous
  have hb : Continuous b := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases hCover x with hxU | hxV
    · exact hbUcont.continuousAt (hU.mem_nhds hxU)
    · exact hbVcont.continuousAt (hV.mem_nhds hxV)
  exact ⟨⟨b,hb⟩,hbU,hbV⟩

private theorem extend_zero_off_closed_inside_open
    {Z : Type u} [TopologicalSpace Z]
    (U K : Set Z) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (f : C(U,ℝ))
    (hZero : ∀ x : U, x.val ∉ K → f x = 0) :
    ∃ B : C(Z,ℝ),
      (∀ x : U, B x.val = f x) ∧
      (∀ x : Z, x ∉ K → B x = 0) := by
  classical
  let V : Set Z := Kᶜ
  have hV : IsOpen V := hK.isOpen_compl
  have hCover (x : Z) : x ∈ U ∨ x ∈ V := by
    by_cases hx : x ∈ K
    · exact Or.inl (hKU hx)
    · exact Or.inr hx
  let g : C(V,ℝ) := ⟨fun _ => 0,continuous_const⟩
  have hAgree (x : Z) (hxU : x ∈ U) (hxV : x ∈ V) :
      f ⟨x,hxU⟩ = g ⟨x,hxV⟩ := by
    exact hZero ⟨x,hxU⟩ hxV
  obtain ⟨B,hBU,hBV⟩ :=
    glue_open_subtype_real_maps U V hU hV hCover f g hAgree
  refine ⟨B,hBU,?_⟩
  intro x hx
  exact hBV ⟨x,hx⟩


private theorem puncturedTubePatch_isOpen
    (K U : Set SphereChart.E4) (hU : IsOpen U) :
    IsOpen {x : ULift.{u} {a : SphereChart.E4 // a ∉ K} | x.down.val ∈ U} :=
  hU.preimage (continuous_subtype_val.comp continuous_uliftDown)

private theorem actual_punctured_tube_coordinates
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (K : Set SphereChart.E4)
    (hRange : Set.range i ⊆ K) (ε : ℝ) (U : Set SphereChart.E4)
    (H : {n : normalTotalSpace X i // ‖n.val.2‖ < ε} ≃ₜ U)
    (hH : ∀ n : {n : normalTotalSpace X i // ‖n.val.2‖ < ε},
      (H n).val = i n.val.val.1 + n.val.val.2)
    (Ejoint : C(Set.Ioo (0 : ℝ) ε × unitNormalTotalSpace X i,
      ULift.{u} {a : SphereChart.E4 // a ∉ K}))
    (hEjoint : ∀ rv : Set.Ioo (0 : ℝ) ε × unitNormalTotalSpace X i,
      (Ejoint rv).down.val = i rv.2.val.1 + (rv.1 : ℝ) • rv.2.val.2) :
    ∃ coords : C({x : ULift.{u} {a : SphereChart.E4 // a ∉ K} | x.down.val ∈ U},
        Set.Ioo (0 : ℝ) ε × unitNormalTotalSpace X i),
      (∀ x, ((coords x).1 : ℝ) =
        ‖(H.symm ⟨x.val.down.val, x.property⟩).val.val.2‖) ∧
      (∀ x, Ejoint (coords x) = x.val) ∧
      (∀ rv, (Ejoint rv).down.val ∈ U) ∧
      (∀ rv (hxU : (Ejoint rv).down.val ∈ U), coords ⟨Ejoint rv, hxU⟩ = rv) := by
  classical
  let D := {n : normalTotalSpace X i // ‖n.val.2‖ < ε}
  let Y := unitNormalTotalSpace X i
  let ZU := {x : ULift.{u} {a : SphereChart.E4 // a ∉ K} | x.down.val ∈ U}
  let raw : ZU → D := fun x => H.symm ⟨x.val.down.val, x.property⟩
  let base : ZU → X := fun x => (raw x).val.val.1
  let nu : ZU → SphereChart.E4 := fun x => (raw x).val.val.2
  let radius : ZU → ℝ := fun x => ‖nu x‖
  have hForward (x : ZU) : i (base x) + nu x = x.val.down.val := by
    have h := hH (raw x)
    change (H (raw x)).val = i (base x) + nu x at h
    have hInv : (H (raw x)).val = x.val.down.val :=
      congrArg Subtype.val (H.apply_symm_apply ⟨x.val.down.val, x.property⟩)
    exact h.symm.trans hInv
  have hNuNe (x : ZU) : nu x ≠ 0 := by
    intro hZero
    apply x.val.down.property
    apply hRange
    exact ⟨base x, by simpa [hZero] using hForward x⟩
  have hRadiusPos (x : ZU) : 0 < radius x := norm_pos_iff.mpr (hNuNe x)
  have hRadiusLt (x : ZU) : radius x < ε := (raw x).property
  have hUnitNorm (x : ZU) : ‖(radius x)⁻¹ • nu x‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt (hRadiusPos x))]
    change (radius x)⁻¹ * radius x = 1
    exact inv_mul_cancel₀ (ne_of_gt (hRadiusPos x))
  let unit : ZU → Y := fun x =>
    ⟨(base x, (radius x)⁻¹ • nu x),
      (normalPlane X i (base x)).smul_mem ((radius x)⁻¹) (raw x).val.property,
      hUnitNorm x⟩
  have hAmbient : Continuous (fun x : ZU => x.val.down.val) :=
    continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)
  have hInU : Continuous (fun x : ZU => (⟨x.val.down.val, x.property⟩ : U)) :=
    hAmbient.subtype_mk _
  have hRaw : Continuous raw := H.symm.continuous.comp hInU
  have hPair : Continuous (fun x : ZU => (raw x).val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hRaw)
  have hBase : Continuous base := hPair.fst
  have hNu : Continuous nu := hPair.snd
  have hRadius : Continuous radius := hNu.norm
  have hUnit : Continuous unit :=
    (hBase.prodMk
      ((hRadius.inv₀ (fun x => ne_of_gt (hRadiusPos x))).smul hNu)).subtype_mk _
  let coords : C(ZU, Set.Ioo (0 : ℝ) ε × Y) :=
    ⟨fun x => (⟨radius x, hRadiusPos x, hRadiusLt x⟩, unit x),
      (hRadius.subtype_mk (fun x => ⟨hRadiusPos x, hRadiusLt x⟩)).prodMk hUnit⟩
  have hRadialNorm (rv : Set.Ioo (0 : ℝ) ε × Y) :
      ‖(rv.1 : ℝ) • rv.2.val.2‖ = (rv.1 : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt rv.1.property.1),
      rv.2.property.2, mul_one]
  let radialDisk : Set.Ioo (0 : ℝ) ε × Y → D := fun rv =>
    ⟨⟨(rv.2.val.1, (rv.1 : ℝ) • rv.2.val.2),
      (normalPlane X i rv.2.val.1).smul_mem (rv.1 : ℝ) rv.2.property.1⟩,
      by rw [hRadialNorm rv]; exact rv.1.property.2⟩
  have hEeq (rv : Set.Ioo (0 : ℝ) ε × Y) :
      (Ejoint rv).down.val = (H (radialDisk rv)).val := by
    calc
      (Ejoint rv).down.val = i rv.2.val.1 + (rv.1 : ℝ) • rv.2.val.2 := hEjoint rv
      _ = (H (radialDisk rv)).val := (hH (radialDisk rv)).symm
  have hEInU (rv : Set.Ioo (0 : ℝ) ε × Y) : (Ejoint rv).down.val ∈ U := by
    rw [hEeq rv]
    exact (H (radialDisk rv)).property
  have hRawRadial (rv : Set.Ioo (0 : ℝ) ε × Y)
      (hxU : (Ejoint rv).down.val ∈ U) : raw ⟨Ejoint rv, hxU⟩ = radialDisk rv := by
    change H.symm ⟨(Ejoint rv).down.val, hxU⟩ = radialDisk rv
    have hy : (⟨(Ejoint rv).down.val, hxU⟩ : U) = H (radialDisk rv) :=
      Subtype.ext (hEeq rv)
    rw [hy, H.symm_apply_apply]
  have hRadiusRadial (rv : Set.Ioo (0 : ℝ) ε × Y)
      (hxU : (Ejoint rv).down.val ∈ U) : radius ⟨Ejoint rv, hxU⟩ = (rv.1 : ℝ) := by
    change ‖(raw ⟨Ejoint rv, hxU⟩).val.val.2‖ = (rv.1 : ℝ)
    rw [hRawRadial rv hxU]
    exact hRadialNorm rv
  have hUnitRadial (rv : Set.Ioo (0 : ℝ) ε × Y)
      (hxU : (Ejoint rv).down.val ∈ U) : unit ⟨Ejoint rv, hxU⟩ = rv.2 := by
    apply Subtype.ext
    apply Prod.ext
    · change (raw ⟨Ejoint rv, hxU⟩).val.val.1 = rv.2.val.1
      rw [hRawRadial rv hxU]
    · change (radius ⟨Ejoint rv, hxU⟩)⁻¹ •
        (raw ⟨Ejoint rv, hxU⟩).val.val.2 = rv.2.val.2
      rw [hRadiusRadial rv hxU, hRawRadial rv hxU]
      change (rv.1 : ℝ)⁻¹ • (rv.1 : ℝ) • rv.2.val.2 = rv.2.val.2
      exact inv_smul_smul₀ (ne_of_gt rv.1.property.1) _
  refine ⟨coords, ?_, ?_, hEInU, ?_⟩
  · intro x
    rfl
  · intro x
    apply ULift.ext
    apply Subtype.ext
    rw [hEjoint]
    change i (base x) + (radius x) • ((radius x)⁻¹ • nu x) = x.val.down.val
    rw [smul_inv_smul₀ (ne_of_gt (hRadiusPos x))]
    exact hForward x
  · intro rv hxU
    apply Prod.ext
    · apply Subtype.ext
      exact hRadiusRadial rv hxU
    · exact hUnitRadial rv hxU


private theorem circle_correction_from_real
    {Z : Type u} [TopologicalSpace Z]
    (G : C(Z,AddCircle (1 : ℝ))) (B : C(Z,ℝ)) :
    ∃ Ftilde : C(Z,AddCircle (1 : ℝ)),
      (∀ x : Z, Ftilde x = G x + (B x : AddCircle (1 : ℝ))) ∧
      ∃ hom : ContinuousMap.Homotopy G Ftilde,
        ∀ sx : I × Z, hom sx = G sx.2 +
          (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ)) := by
  have hq : Continuous (fun r : ℝ => (r : AddCircle (1 : ℝ))) :=
    AddCircle.continuous_mk' (1 : ℝ)
  let Ftilde : C(Z,AddCircle (1 : ℝ)) :=
    ⟨fun x => G x + (B x : AddCircle (1 : ℝ)),
      G.continuous.add (hq.comp B.continuous)⟩
  let hom : ContinuousMap.Homotopy G Ftilde :=
    { toFun := fun sx => G sx.2 +
        (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := (G.continuous.comp continuous_snd).add
        (hq.comp ((continuous_subtype_val.comp continuous_fst).mul
          (B.continuous.comp continuous_snd)))
      map_zero_left := by
        intro x
        simp
      map_one_left := by
        intro x
        simp [Ftilde] }
  exact ⟨Ftilde,fun _x => rfl,hom,fun _sx => rfl⟩

private theorem actual_global_polar_circle_correction
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] [CompactSpace X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (K : Set SphereChart.E4) (hRangeK : Set.range i ⊆ K)
    (epsilon : ℝ) (hEpsilon : 0 < epsilon)
    (U : Set SphereChart.E4) (hU : IsOpen U)
    (H : literalNormalDisk X i epsilon ≃ₜ U)
    (hH : ∀ n : literalNormalDisk X i epsilon,
      (H n).val = i n.val.val.1 + n.val.val.2)
    (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ K},AddCircle (1 : ℝ)))
    (phi : C(unitNormalTotalSpace X i,AddCircle (1 : ℝ)))
    (Ejoint : C(Set.Ioo (0 : ℝ) epsilon × unitNormalTotalSpace X i,
      ULift.{u} {x : SphereChart.E4 // x ∉ K}))
    (hEjoint : ∀ rv : Set.Ioo (0 : ℝ) epsilon × unitNormalTotalSpace X i,
      (Ejoint rv).down.val = i rv.2.val.1 + (rv.1 : ℝ) • rv.2.val.2)
    (Djoint : C(Set.Ioo (0 : ℝ) epsilon × unitNormalTotalSpace X i,ℝ))
    (hCompare : ∀ rv : Set.Ioo (0 : ℝ) epsilon × unitNormalTotalSpace X i,
      phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))) :
    let Z := ULift.{u} {x : SphereChart.E4 // x ∉ K}
    let Cinner : Set SphereChart.E4 := innerNormalCarrier X i epsilon
    IsCompact Cinner ∧ IsClosed Cinner ∧ Cinner ⊆ U ∧
    ∃ B : C(Z,ℝ),
      (∀ x : Z, x.down.val ∉ Cinner → B x = 0) ∧
      (∀ rv : Set.Ioo (0 : ℝ) epsilon × unitNormalTotalSpace X i,
        B (Ejoint rv) = radialCutoff epsilon (rv.1 : ℝ) * Djoint rv) ∧
      ∃ Ftilde : C(Z,AddCircle (1 : ℝ)),
        (∀ x : Z, Ftilde x = G x + (B x : AddCircle (1 : ℝ))) ∧
        (∀ x : Z, x.down.val ∉ Cinner → Ftilde x = G x) ∧
        ∃ hom : ContinuousMap.Homotopy G Ftilde,
          (∀ sx : I × Z, hom sx = G sx.2 +
            (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))) ∧
          ∀ rv : Set.Ioo (0 : ℝ) epsilon × unitNormalTotalSpace X i,
            (rv.1 : ℝ) < epsilon / 4 → Ftilde (Ejoint rv) = phi rv.2 := by
  dsimp only
  let Z := ULift.{u} {x : SphereChart.E4 // x ∉ K}
  let Cinner : Set SphereChart.E4 := innerNormalCarrier X i epsilon
  have hPn : Continuous (normalProjector X i) :=
    (actual_smooth_normal_projector_and_local_frames X i hiSmooth hiImm).1.continuous
  have hFixed : ∀ (p : X) (v : SphereChart.E4),
      v ∈ normalPlane X i p ↔ normalProjector X i p v = v := by
    intro p v
    change v ∈ normalPlane X i p ↔ (normalPlane X i p).starProjection v = v
    exact (normalPlane X i p).starProjection_eq_self_iff.symm
  obtain ⟨hCcompact,hCclosed,hCsub⟩ :=
    innerNormalCarrier_compact_closed_subset X i hiSmooth.continuous
      (normalProjector X i) hPn hFixed epsilon hEpsilon U H hH
  let Uo : Set Z := {x | x.down.val ∈ U}
  let Co : Set Z := {x | x.down.val ∈ Cinner}
  have hAmbient : Continuous (fun x : Z => x.down.val) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUo : IsOpen Uo := hU.preimage hAmbient
  have hCo : IsClosed Co := hCclosed.preimage hAmbient
  have hCoUo : Co ⊆ Uo := by
    intro x hx
    exact hCsub hx
  obtain ⟨coords,hRadius,hReconstruct,hEInU,hInverse⟩ :=
    actual_punctured_tube_coordinates X i K hRangeK epsilon U H hH Ejoint hEjoint
  let BU : C(Uo,ℝ) :=
    ⟨fun x => radialCutoff epsilon ((coords x).1 : ℝ) * Djoint (coords x),
      ((continuous_radialCutoff epsilon).comp
        (continuous_subtype_val.comp coords.continuous.fst)).mul
        (Djoint.continuous.comp coords.continuous)⟩
  have hRadialCarrier
      (rv : Set.Ioo (0 : ℝ) epsilon × unitNormalTotalSpace X i)
      (hr : (rv.1 : ℝ) ≤ epsilon / 2) : (Ejoint rv).down.val ∈ Cinner := by
    change (Ejoint rv).down.val ∈
      normalTubeAddition X i '' innerNormalVectors X i epsilon
    refine ⟨(rv.2.val.1,(rv.1 : ℝ) • rv.2.val.2),?_,?_⟩
    · change (rv.1 : ℝ) • rv.2.val.2 ∈ normalPlane X i rv.2.val.1 ∧
        ‖(rv.1 : ℝ) • rv.2.val.2‖ ≤ epsilon / 2
      refine ⟨(normalPlane X i rv.2.val.1).smul_mem (rv.1 : ℝ) rv.2.property.1,?_⟩
      rw [norm_smul,Real.norm_of_nonneg (le_of_lt rv.1.property.1),
        rv.2.property.2,mul_one]
      exact hr
    · exact (hEjoint rv).symm
  have hBUzero (x : Uo) (hx : x.val ∉ Co) : BU x = 0 := by
    have hr : epsilon / 2 < ((coords x).1 : ℝ) := by
      by_contra hn
      have hIn := hRadialCarrier (coords x) (le_of_not_gt hn)
      have hAmbientEq := congrArg (fun z : Z => z.down.val) (hReconstruct x)
      apply hx
      change x.val.down.val ∈ Cinner
      rw [← hAmbientEq]
      exact hIn
    change radialCutoff epsilon ((coords x).1 : ℝ) * Djoint (coords x) = 0
    rw [radialCutoff_eq_zero epsilon ((coords x).1 : ℝ) hEpsilon (le_of_lt hr),zero_mul]
  obtain ⟨B,hBU,hBzero⟩ :=
    extend_zero_off_closed_inside_open Uo Co hUo hCo hCoUo BU hBUzero
  have hBradial (rv : Set.Ioo (0 : ℝ) epsilon × unitNormalTotalSpace X i) :
      B (Ejoint rv) = radialCutoff epsilon (rv.1 : ℝ) * Djoint rv := by
    have h := hBU (⟨Ejoint rv,hEInU rv⟩ : Uo)
    change B (Ejoint rv) =
      radialCutoff epsilon ((coords ⟨Ejoint rv,hEInU rv⟩).1 : ℝ) *
        Djoint (coords ⟨Ejoint rv,hEInU rv⟩) at h
    rw [hInverse rv (hEInU rv)] at h
    exact h
  obtain ⟨Ftilde,hFtilde,hom,hHom⟩ := circle_correction_from_real G B
  refine ⟨hCcompact,hCclosed,hCsub,B,hBzero,hBradial,Ftilde,hFtilde,?_,hom,hHom,?_⟩
  · intro x hx
    rw [hFtilde x,hBzero x hx]
    simp
  · intro rv hr
    rw [hFtilde (Ejoint rv),hBradial rv,
      radialCutoff_eq_one epsilon (rv.1 : ℝ) hEpsilon (le_of_lt hr),one_mul]
    exact (hCompare rv).symm


-- Actual public packet facts, no assumed compactness/range provider.
private theorem actual_packet_compactSigma
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) : CompactSpace P.Sigma := by
  have h0 := P.facts
  unfold ballSafePacketFacts at h0
  have h8 := h0.2.2.2.2.2.2.2.2
  have h16 := h8.2.2.2.2.2.2.2.2
  have h24 := h16.2.2.2.2.2.2.2.2
  have h32 := h24.2.2.2.2.2.2.2.2
  have h40 := h32.2.2.2.2.2.2.2.2
  have h48 := h40.2.2.2.2.2.2.2.2
  have h56 := h48.2.2.2.2.2.2.2.2
  have h64 := h56.2.2.2.2.2.2.2.2
  exact h64.2.1

private theorem actual_packet_range_iSigma_subset_K
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) : Set.range P.iSigma ⊆ P.K := by
  rintro x ⟨p, rfl⟩
  exact p.down.property


/-- All original packet conclusions and the actual continuous global polar-circle germ. -/
theorem ball_safe_packet_actual_polar_circle_germ :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      (
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
      ) ∧
      let rAnchor : Set.Ioo (0 : ℝ) epsilonTube :=
        ⟨epsilonTube / 2, by constructor <;> linarith⟩
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + (rAnchor : ℝ) • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  (
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
                  ) ∧
          ∃ unitNu : C(P.Sigma,Y),
            (∀ p : P.Sigma, (unitNu p).val = (p,sInfinity p)) ∧
          ∃ b : C(P.Sigma,ℝ),
            (∀ p : P.Sigma, (b p : AddCircle (1 : ℝ)) = g (unitNu p)) ∧
          ∃ psi : C(Y,Circle),
            (∀ v : Y, (psi v : ℂ) =
              Complex.mk ⟪sInfinity v.val.1,v.val.2⟫_ℝ
                ⟪tInfinity v.val.1,v.val.2⟫_ℝ) ∧
          ∃ phi : C(Y,AddCircle (1 : ℝ)),
            (∀ v : Y, phi v =
              (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi v)) ∧
            (∀ p : P.Sigma, phi (unitNu p) = 0) ∧
            (∀ (t : ℝ) (v : Y), phi (rho t v) = (t : AddCircle (1 : ℝ)) + phi v) ∧
            (∀ v : Y, phi v = g v - (b v.val.1 : AddCircle (1 : ℝ))) ∧
          ∃ Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,
              ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (Ejoint rv).down.val = P.iSigma rv.2.val.1 + rv.1.val • rv.2.val.2) ∧
            (∀ v : Y, Ejoint (rAnchor,v) = E v) ∧
          ∃ Djoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,ℝ),
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))
            ) ∧
          let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
          let Cinner : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 2}
          IsCompact Cinner ∧ IsClosed Cinner ∧ Cinner ⊆ (T '' D) ∧
          ∃ B : C(Z,ℝ),
            (∀ x : Z, x.down.val ∉ Cinner → B x = 0) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              B (Ejoint rv) =
                max 0 (min 1 ((epsilonTube / 2 - (rv.1 : ℝ)) / (epsilonTube / 4))) *
                  Djoint rv) ∧
          ∃ Gpolar : C(Z,AddCircle (1 : ℝ)),
            (∀ x : Z, Gpolar x = G x + (B x : AddCircle (1 : ℝ))) ∧
            (∀ x : Z, x.down.val ∉ Cinner → Gpolar x = G x) ∧
          ∃ hom : ContinuousMap.Homotopy G Gpolar,
            (∀ sx : I × Z, hom sx = G sx.2 +
              (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → Gpolar (Ejoint rv) = phi rv.2) ∧
          ∃ PsiPolar : C(Z,Circle),
            (∀ x : Z, PsiPolar x =
              AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (Gpolar x)) ∧
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2
) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
      hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
      epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
      hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,
      E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
      sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,
      unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,
      Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare⟩ :=
    Task0304ActualPacketCoherentPolarComparison.ball_safe_packet_actual_coherent_polar_comparison
      e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  letI : CompactSpace P.Sigma := actual_packet_compactSigma m hm h2 w P
  let N := normalTotalSpace P.Sigma P.iSigma
  let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  let tubeSet : Set SphereChart.E4 := T '' D
  let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
  obtain ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,
      Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear⟩ :=
    actual_global_polar_circle_correction P.Sigma P.iSigma hiSmooth hiImm
      P.K (actual_packet_range_iSigma_subset_K m hm h2 w P)
      epsilonTube hEpsilonTube tubeSet hU H hForward
      G phi Ejoint hJointFormula Djoint hJointCompare
  let hCircle : AddCircle (1 : ℝ) ≃ₜ Circle :=
    AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  let PsiPolar : C(Z,Circle) := hCircle.toContinuousMap.comp Gpolar
  have hPsiPolar : ∀ x : Z, PsiPolar x =
      AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (Gpolar x) :=
    fun _ => rfl
  have hNearPsi : ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) ×
      unitNormalTotalSpace P.Sigma P.iSigma,
      (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2 := by
    intro rv hr
    calc
      PsiPolar (Ejoint rv) = hCircle (Gpolar (Ejoint rv)) := rfl
      _ = hCircle (phi rv.2) := congrArg hCircle (hNear rv hr)
      _ = psi rv.2 := by
        rw [hPhi rv.2]
        exact hCircle.apply_symm_apply (psi rv.2)
  exact ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
    hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
    epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
    hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,
    E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
    sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,
    unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,
    Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,
    hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,
    Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketPolarCircleGerm
