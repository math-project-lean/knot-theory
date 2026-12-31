import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalOrbitDegree
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmoothNormalProjector
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic

/-!
SOURCE-ONLY M387 actual original-packet smooth unit normal section consumer.
One call to the actual orbit-degree/equivariant-correction parent supplies all
SAME choices. Inside each SAME positive-r E/Q/g scope, phase normalization and
actual M356 local frames supply s0; actual ambient smooth approximation at
precision 1/8, actual normal starProjection, and nonzero normalization supply
sInfinity with error < 1/2. No original hypothesis or provider is added.
No joint-r regularity, second smooth field, full framing, phase germ, W,
unit-ball containment, Gauss, or core completion is asserted. Native/printer
execution awaits actual Root gate/registration and strict parent availability.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace
namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalSection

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

/- The following ten private declarations are copied verbatim from the M384
source-only fragment reviewed independently by M386. No separate generic
registered module or abstract section provider is introduced. -/
private def phaseCircle : AddCircle (1 : ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)

private theorem phaseCircle_zero : phaseCircle 0 = 1 := by
  rw [phaseCircle,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero]

private theorem phaseCircle_add (a b : AddCircle (1 : ℝ)) :
    phaseCircle (a+b) = phaseCircle a * phaseCircle b := by
  simp only [phaseCircle,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]

/-- The real-time hypothesis is literally the form proposed by M383. -/
private theorem real_to_phase_equivariance
    {Y : Type u} [TopologicalSpace Y]
    (Ru : C(Circle × Y,Y)) (g : C(Y,AddCircle (1 : ℝ)))
    (hReal : ∀ t : ℝ, ∀ v : Y,
      g (Ru (phaseCircle (t : AddCircle (1 : ℝ)),v)) =
        (t : AddCircle (1 : ℝ)) + g v) :
    ∀ a : AddCircle (1 : ℝ), ∀ v : Y,
      g (Ru (phaseCircle a,v)) = a + g v := by
  intro a v
  induction a using QuotientAddGroup.induction_on
  exact hReal _ v

private def phaseNormalize
    {Y : Type u} [TopologicalSpace Y]
    (Ru : C(Circle × Y,Y)) (g : C(Y,AddCircle (1 : ℝ))) : C(Y,Y) :=
  ⟨fun v => Ru (phaseCircle (-g v),v),
    Ru.continuous.comp
      ((phaseCircle.continuous.comp g.continuous.neg).prodMk continuous_id)⟩

private theorem phaseNormalize_zero
    {Y : Type u} [TopologicalSpace Y]
    (Ru : C(Circle × Y,Y)) (g : C(Y,AddCircle (1 : ℝ)))
    (hAdd : ∀ a : AddCircle (1 : ℝ), ∀ v : Y,
      g (Ru (phaseCircle a,v)) = a + g v) (v : Y) :
    g (phaseNormalize Ru g v) = 0 := by
  change g (Ru (phaseCircle (-g v),v)) = 0
  rw [hAdd]
  exact neg_add_cancel (g v)

private theorem phaseNormalize_orbit
    {Y : Type u} [TopologicalSpace Y]
    (Ru : C(Circle × Y,Y))
    (hMul : ∀ z w : Circle, ∀ v : Y, Ru (z*w,v) = Ru (z,Ru (w,v)))
    (g : C(Y,AddCircle (1 : ℝ)))
    (hAdd : ∀ a : AddCircle (1 : ℝ), ∀ v : Y,
      g (Ru (phaseCircle a,v)) = a + g v) (z : Circle) (v : Y) :
    phaseNormalize Ru g (Ru (z,v)) = phaseNormalize Ru g v := by
  obtain ⟨a,rfl⟩ := phaseCircle.surjective z
  change Ru (phaseCircle (-g (Ru (phaseCircle a,v))),Ru (phaseCircle a,v)) =
    Ru (phaseCircle (-g v),v)
  rw [hAdd,← hMul,← phaseCircle_add]
  have hphase : -(a+g v)+a = -g v := by abel
  rw [hphase]

private theorem phaseNormalize_fix_of_zero
    {Y : Type u} [TopologicalSpace Y]
    (Ru : C(Circle × Y,Y)) (hOne : ∀ v : Y, Ru (1,v) = v)
    (g : C(Y,AddCircle (1 : ℝ))) (v : Y) (hv : g v = 0) :
    phaseNormalize Ru g v = v := by
  change Ru (phaseCircle (-g v),v) = v
  rw [hv,neg_zero,phaseCircle_zero,hOne]

/-- These are ACTUAL local lifts of the literal unit-normal projection, supplied
from actual M356 A, not a frame/section regularity provider premise. -/
private theorem actual_local_unit_sections
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∃ t : C(U,unitNormalTotalSpace X i), ∀ q : U, (t q).val.1 = q.val := by
  let d : OpenPartialHomeomorph X Plane := chartAt Plane p
  have hp : p ∈ d.source := mem_chart_source Plane p
  have hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X :=
    IsManifold.chart_mem_maximalAtlas p
  obtain ⟨V,hV,hpV,hVsub,A,hA,hFrame⟩ :=
    (actual_smooth_normal_projector_and_local_frames X i hiSmooth hiImm).2
      d hd (d p) (d.map_source hp)
  let U : Set X := {q | q ∈ d.source ∧ d q ∈ V}
  have hU : IsOpen U := d.continuousOn.isOpen_inter_preimage d.open_source hV
  have hpU : p ∈ U := ⟨hp,hpV⟩
  let e0 : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  let u0 : U → SphereChart.E4 := fun q => A (d q.val) e0
  have hOp : Continuous (fun q : U => A (d q.val)) :=
    (hA.continuousOn.comp
      (d.continuousOn.mono (show U ⊆ d.source from fun q hq => hq.1))
      (show MapsTo d U V from fun q hq => hq.2)).domRestrict
  have hu0 : Continuous u0 := hOp.clm_apply continuous_const
  have huN (q : U) : u0 q ∈ normalPlane X i q.val := by
    have hm : u0 q ∈ (A (d q.val)).range := ⟨e0,rfl⟩
    rw [(hFrame _ q.property.2).2,d.left_inv q.property.1] at hm
    exact hm
  have huNorm (q : U) : ‖u0 q‖ = 1 :=
    ((hFrame _ q.property.2).1.norm_map_of_map_zero
      (map_zero (A (d q.val))) e0).trans he0
  let t : C(U,unitNormalTotalSpace X i) :=
    ⟨fun q => ⟨(q.val,u0 q),huN q,huNorm q⟩,
      (continuous_subtype_val.prodMk hu0).subtype_mk _⟩
  exact ⟨U,hU,hpU,t,fun q => rfl⟩

/-- Main integration fragment. The action laws and g are those of the SAME
actual intrinsic unit-normal bundle. Free action is retained as the M340
interface hypothesis; transitivity plus equivariance already suffice for the
normalization descent, so no additional freeness provider is manufactured. -/
private theorem continuous_unit_normal_section_of_equivariant
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (Ru : C(Circle × unitNormalTotalSpace X i,unitNormalTotalSpace X i))
    (hBase : ∀ z : Circle, ∀ v : unitNormalTotalSpace X i,
      (Ru (z,v)).val.1 = v.val.1)
    (hOne : ∀ v : unitNormalTotalSpace X i, Ru (1,v) = v)
    (hMul : ∀ z w : Circle, ∀ v : unitNormalTotalSpace X i,
      Ru (z*w,v) = Ru (z,Ru (w,v)))
    (hTrans : ∀ v w : unitNormalTotalSpace X i, v.val.1 = w.val.1 →
      ∃! z : Circle, Ru (z,v) = w)
    (hFree : ∀ z : Circle, ∀ v : unitNormalTotalSpace X i, Ru (z,v) = v ↔ z = 1)
    (g : C(unitNormalTotalSpace X i,AddCircle (1 : ℝ)))
    (hReal : ∀ t : ℝ, ∀ v : unitNormalTotalSpace X i,
      g (Ru (phaseCircle (t : AddCircle (1 : ℝ)),v)) =
        (t : AddCircle (1 : ℝ)) + g v) :
    ∃ s : C(X,SphereChart.E4),
      (∀ p : X, s p ∈ normalPlane X i p ∧ ‖s p‖ = 1) ∧
      (∀ v : unitNormalTotalSpace X i,
        (Ru (phaseCircle (-g v),v)).val = (v.val.1,s v.val.1)) ∧
      (∀ v : unitNormalTotalSpace X i, g v = 0 ↔ v.val.2 = s v.val.1) := by
  classical
  let Y := unitNormalTotalSpace X i
  have hAdd := real_to_phase_equivariance Ru g hReal
  let n : C(Y,Y) := phaseNormalize Ru g
  have hnBase (v : Y) : (n v).val.1 = v.val.1 := hBase _ v
  have hnZero (v : Y) : g (n v) = 0 := phaseNormalize_zero Ru g hAdd v
  have hnFibre (v w : Y) (hvw : v.val.1 = w.val.1) : n v = n w := by
    obtain ⟨z,hz,_⟩ := hTrans v w hvw
    rw [← hz]
    exact (phaseNormalize_orbit Ru hMul g hAdd z v).symm
  have hFibreNonempty : ∀ p : X, ∃ v : Y, v.val.1 = p := by
    intro p
    obtain ⟨U,hU,hp,t,ht⟩ := actual_local_unit_sections X i hiSmooth hiImm p
    exact ⟨t ⟨p,hp⟩,ht ⟨p,hp⟩⟩
  choose raw hRaw using hFibreNonempty
  let S : X → Y := fun p => n (raw p)
  have hSBase (p : X) : (S p).val.1 = p := (hnBase (raw p)).trans (hRaw p)
  have hSContinuous : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨U,hU,hp,t,ht⟩ := actual_local_unit_sections X i hiSmooth hiImm p
    have hLocal : Continuous (fun q : U => n (t q)) := n.continuous.comp t.continuous
    have hEq (q : U) : S q.val = n (t q) := by
      exact hnFibre (raw q.val) (t q) ((hRaw q.val).trans (ht q).symm)
    have hRestricted : Continuous (fun q : U => S q.val) :=
      hLocal.congr (fun q => (hEq q).symm)
    have hWithin : ContinuousWithinAt S U p :=
      (continuousWithinAt_iff_continuousAt_domRestrict S hp).mpr hRestricted.continuousAt
    exact hWithin.continuousAt (hU.mem_nhds hp)
  let Sm : C(X,Y) := ⟨S,hSContinuous⟩
  let vec : C(Y,SphereChart.E4) :=
    ⟨fun v => v.val.2,continuous_snd.comp continuous_subtype_val⟩
  let s : C(X,SphereChart.E4) := vec.comp Sm
  have hNormal (p : X) : s p ∈ normalPlane X i p ∧ ‖s p‖ = 1 := by
    constructor
    · change (S p).val.2 ∈ normalPlane X i p
      have hm := (S p).property.1
      simpa only [hSBase p] using hm
    · exact (S p).property.2
  have hPair (v : Y) : (n v).val = (v.val.1,s v.val.1) := by
    have hSelected : n v = S v.val.1 := hnFibre v (raw v.val.1) (hRaw v.val.1).symm
    apply Prod.ext
    · exact hnBase v
    · exact congrArg (fun w : Y => w.val.2) hSelected
  refine ⟨s,hNormal,hPair,?_⟩
  intro v
  constructor
  · intro hv
    have hfix : n v = v := phaseNormalize_fix_of_zero Ru hOne g v hv
    have hvec := congrArg Prod.snd (hPair v)
    simpa only [hfix] using hvec
  · intro hv
    have hEq : v = n v := by
      apply Subtype.ext
      apply Prod.ext
      · exact (hnBase v).symm
      · exact hv.trans (congrArg Prod.snd (hPair v)).symm
    exact (congrArg g hEq).trans (hnZero v)


-- Actual Euclidean projection; no contractivity/provider premise is added.
private theorem projection_normalization_bounds
    (N : Submodule ℝ SphereChart.E4) (a s0 : SphereChart.E4)
    (hs0 : s0 ∈ N) (hsnorm : ‖s0‖ = 1)
    (herror : ‖a - s0‖ < (1 / 8 : ℝ)) :
    let v := N.starProjection a
    v ∈ N ∧ v ≠ 0 ∧ (‖v‖⁻¹ : ℝ) • v ∈ N ∧
      ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 ∧
      ‖(‖v‖⁻¹ : ℝ) • v - s0‖ < (1 / 4 : ℝ) ∧
      ‖(‖v‖⁻¹ : ℝ) • v - s0‖ < (1 / 2 : ℝ) := by
  let v : SphereChart.E4 := N.starProjection a
  let u : SphereChart.E4 := (‖v‖⁻¹ : ℝ) • v
  change v ∈ N ∧ v ≠ 0 ∧ u ∈ N ∧ ‖u‖ = 1 ∧
    ‖u - s0‖ < (1 / 4 : ℝ) ∧ ‖u - s0‖ < (1 / 2 : ℝ)
  have hvmem : v ∈ N := N.starProjection_apply_mem a
  have hfix : N.starProjection s0 = s0 := N.starProjection_eq_self_iff.mpr hs0
  have hverr : ‖v - s0‖ < (1 / 8 : ℝ) := by
    calc
      ‖v - s0‖ = ‖N.starProjection (a - s0)‖ := by
        change ‖N.starProjection a - s0‖ = ‖N.starProjection (a - s0)‖
        rw [map_sub, hfix]
      _ ≤ ‖a - s0‖ := N.norm_starProjection_apply_le (a - s0)
      _ < (1 / 8 : ℝ) := herror
  have hv : v ≠ 0 := by
    intro hv0
    have hbad := hverr
    rw [hv0, zero_sub, norm_neg, hsnorm] at hbad
    norm_num at hbad
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have humem : u ∈ N := N.smul_mem _ hvmem
  have hunorm : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hunitdiff : ‖u - v‖ = |1 - ‖v‖| := by
    calc
      ‖u - v‖ = ‖((‖v‖⁻¹ : ℝ) - 1) • v‖ := by
        change ‖(‖v‖⁻¹ : ℝ) • v - v‖ = ‖((‖v‖⁻¹ : ℝ) - 1) • v‖
        rw [sub_smul, one_smul]
      _ = |‖v‖⁻¹ - 1| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |(‖v‖⁻¹ - 1) * ‖v‖| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg v)]
      _ = |1 - ‖v‖| := by
        rw [sub_mul, inv_mul_cancel₀ hn.ne', one_mul]
  have habs : |1 - ‖v‖| ≤ ‖v - s0‖ := by
    calc
      |1 - ‖v‖| = |‖v‖ - 1| := abs_sub_comm _ _
      _ ≤ ‖v - s0‖ := by
        simpa only [hsnorm] using (abs_norm_sub_norm_le v s0)
  have htwo : ‖u - s0‖ ≤ 2 * ‖v - s0‖ := by
    calc
      ‖u - s0‖ ≤ ‖u - v‖ + ‖v - s0‖ := by
        simpa only [dist_eq_norm] using (dist_triangle u v s0)
      _ = |1 - ‖v‖| + ‖v - s0‖ := by rw [hunitdiff]
      _ ≤ ‖v - s0‖ + ‖v - s0‖ := by linarith [habs]
      _ = 2 * ‖v - s0‖ := by ring
  have hquarter : ‖u - s0‖ < (1 / 4 : ℝ) := by linarith [htwo, hverr]
  have hhalf : ‖u - s0‖ < (1 / 2 : ℝ) :=
    hquarter.trans (by norm_num)
  exact ⟨hvmem, hv, humem, hunorm, hquarter, hhalf⟩

/-- Smooth ambient approximation, actual canonical normal projection, and
normalization. Compact/sigma-compact and Hausdorff hypotheses are internal here;
the actual original-packet consumer discharges them from SAME P.facts. -/
private theorem smooth_unit_normal_section_near
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] [SigmaCompactSpace X] [T2Space X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (s0 : C(X,SphereChart.E4))
    (hs0 : ∀ p : X, s0 p ∈ normalPlane X i p ∧ ‖s0 p‖ = 1) :
    ∃ sInfinity : X → SphereChart.E4,
      ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
      (∀ p : X, sInfinity p ∈ normalPlane X i p ∧ ‖sInfinity p‖ = 1) ∧
      (∀ p : X, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) := by
  obtain ⟨a,haApprox,_haSupport⟩ :=
    s0.continuous.exists_contMDiff_approx (𝓡 2) (⊤ : ℕ∞)
      (ε := fun _ : X => (1 / 8 : ℝ)) continuous_const (fun _ => by norm_num)
  have hPn := (actual_smooth_normal_projector_and_local_frames X i hiSmooth hiImm).1
  let v : X → SphereChart.E4 := fun p => normalProjector X i p (a p)
  have hv : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ v :=
    hPn.clm_apply a.contMDiff
  have hBounds (p : X) := projection_normalization_bounds
    (normalPlane X i p) (a p) (s0 p) (hs0 p).1 (hs0 p).2
      (by simpa only [dist_eq_norm] using haApprox p)
  have hvne (p : X) : v p ≠ 0 := (hBounds p).2.1
  have hNorm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun p => ‖v p‖) := by
    intro p
    exact (contDiffAt_norm ℝ (hvne p)).comp_contMDiffAt (hv p)
  have hInvNorm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun p => (‖v p‖)⁻¹) := by
    intro p
    exact (contDiffAt_inv ℝ (norm_ne_zero_iff.mpr (hvne p))).comp_contMDiffAt
      (f := fun q : X => ‖v q‖) (x := p) (hNorm p)
  have hSmul : ContDiff ℝ ∞ (fun z : ℝ × SphereChart.E4 => z.1 • z.2) :=
    contDiff_smul
  have hNormalized : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞
      (fun p => (‖v p‖)⁻¹ • v p) :=
    hSmul.comp_contMDiff (hInvNorm.prodMk_space hv)
  refine ⟨fun p => (‖v p‖)⁻¹ • v p,hNormalized,?_,?_⟩
  · intro p
    exact ⟨(hBounds p).2.2.1,(hBounds p).2.2.2.1⟩
  · intro p
    exact (hBounds p).2.2.2.2.2

/-- Actual compactness and actual embedding are terminal fields of the SAME
original packet's literal facts. No new packet, topology, or structure is chosen. -/
private theorem actual_packet_smoothing_inputs
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    CompactSpace P.Sigma ∧ _root_.Topology.IsEmbedding P.iSigma := by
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
  exact ⟨h64.2.1,h64.2.2.1⟩

/-- All earlier original-packet conclusions and witness choices are retained.
The added section conclusions lie INSIDE each SAME positive-r E/Q/g scope. -/
theorem ball_safe_packet_actual_smooth_normal_section :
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
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ))
) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
      hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
      epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
      hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius⟩ :=
    Task0304ActualPacketNormalOrbitDegree.ball_safe_packet_actual_normal_orbit_degree
      e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  obtain ⟨hCompact,hEmbedding⟩ := actual_packet_smoothing_inputs m hm h2 w P
  letI : CompactSpace P.Sigma := hCompact
  letI : T2Space P.Sigma := hEmbedding.t2Space
  have hActionCopy := hActions
  rcases hActionCopy with ⟨hQuarter,hOrientation,hBasis,hQuarterLaws,
    hRFormula,hROne,hRMul,hRBij,hRuFormula,hRuOne,hRuMul,hRuBij,hRuFiber,hRuFree⟩
  have hRuBase (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma) :
      (Ru (z,v)).val.1 = v.val.1 := (hRuFormula z v).1
  have hRuTrans (v w : unitNormalTotalSpace P.Sigma P.iSigma)
      (hvw : v.val.1 = w.val.1) : ∃! z : Circle, Ru (z,v) = w :=
    hRuFiber v w hvw
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
    hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
    epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
    hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,?_⟩
  intro r hr hrTube
  obtain ⟨E,hE,hDegree,Q,g,hCorrection,hEquiv⟩ := hRadius r hr hrTube
  obtain ⟨s0,hs0,_hPhaseNormalize,hGZero⟩ :=
    continuous_unit_normal_section_of_equivariant P.Sigma P.iSigma hiSmooth hiImm
      Ru hRuBase hRuOne hRuMul hRuTrans hRuFree g hEquiv
  obtain ⟨sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity⟩ :=
    smooth_unit_normal_section_near P.Sigma P.iSigma hiSmooth hiImm s0 hs0
  exact ⟨E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
    sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalSection
