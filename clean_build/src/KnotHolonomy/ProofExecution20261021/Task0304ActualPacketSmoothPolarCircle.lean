import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketPolarCircleGerm
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic

/-!
SOURCE ONLY: actual original-packet relative smooth polar-circle producer.
ONE M407 call retains every old21877 witness. Actual public P.facts supplies
closedK, compactSigma and canonical open-complement instances internally.
SAME H inverse pi/nu and SAME smooth frame prove actual near complex smoothness.
The epsilon/8 closed ambient carrier and epsilon/4 open neighborhood are distinct.
An actual VECTOR relative approximation with precision1/4 is normalized away0.
The actual Circle map remains on original arbitrary-u ULift complement; its
smoothness is stated along literal ULift.up from canonical ambient Opens O.
The literal normalized affine homotopy is fixed on the actual closed S.
No desiredsmooth provider, extraP assumptions, chartonZ, compactS, boundedB/D,
axisextension, compactSupport punctured, regularfibre, unitball/W/Gauss/core claim.
No native/printer/probe/registration run has been made for this source draft.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothPolarCircle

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

open Task0304ActualPacketPolarCircleGerm

section ActualPacketOpenComplement

variable (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
variable (w : ClassicalSliceWitness.{u} (targetKnot m))
variable (P : BallSafeChosenPacket m hm h2 w)

private theorem packet_K_isCompact : IsCompact P.K := by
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
  exact h64.1

private theorem packet_K_isClosed : IsClosed P.K :=
  (packet_K_isCompact m hm h2 w P).isClosed

private def packetOpenComplement :
    TopologicalSpace.Opens KnotHolonomy.Unknotting.SphereChart.E4 :=
  ⟨P.Kᶜ, (packet_K_isClosed m hm h2 w P).isOpen_compl⟩

private theorem packetOpenComplement_isManifold :
    IsManifold 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) ∞
      (packetOpenComplement m hm h2 w P) := by
  infer_instance

private theorem packetOpenComplement_t2 :
    T2Space (packetOpenComplement m hm h2 w P) := by
  exact (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : packetOpenComplement m hm h2 w P →
      KnotHolonomy.Unknotting.SphereChart.E4)).t2Space

private theorem packetOpenComplement_secondCountable :
    SecondCountableTopology (packetOpenComplement m hm h2 w P) := by
  exact (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : packetOpenComplement m hm h2 w P →
      KnotHolonomy.Unknotting.SphereChart.E4)).secondCountableTopology

private theorem packetOpenComplement_locallyCompact :
    LocallyCompactSpace (packetOpenComplement m hm h2 w P) := by
  letI : ProperSpace KnotHolonomy.Unknotting.SphereChart.E4 :=
    FiniteDimensional.proper ℝ KnotHolonomy.Unknotting.SphereChart.E4
  exact (packet_K_isClosed m hm h2 w P).isOpen_compl.locallyCompactSpace

private theorem packetOpenComplement_sigmaCompact :
    SigmaCompactSpace (packetOpenComplement m hm h2 w P) := by
  letI : LocallyCompactSpace (packetOpenComplement m hm h2 w P) :=
    packetOpenComplement_locallyCompact m hm h2 w P
  letI : SecondCountableTopology (packetOpenComplement m hm h2 w P) :=
    packetOpenComplement_secondCountable m hm h2 w P
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

private abbrev packetComplementLift : Type u :=
  ULift.{u} {x : KnotHolonomy.Unknotting.SphereChart.E4 // x ∉ P.K}

private def packetComplementHomeomorph :
    packetOpenComplement m hm h2 w P ≃ₜ packetComplementLift m hm h2 w P :=
  (Homeomorph.ulift : packetComplementLift m hm h2 w P ≃ₜ
    {x : KnotHolonomy.Unknotting.SphereChart.E4 // x ∉ P.K}).symm

private def packetComplementUp :
    C(packetOpenComplement m hm h2 w P, packetComplementLift m hm h2 w P) where
  toFun x := ULift.up x
  continuous_toFun := continuous_uliftUp

private def packetComplementDown :
    C(packetComplementLift m hm h2 w P, packetOpenComplement m hm h2 w P) where
  toFun z := z.down
  continuous_toFun := continuous_uliftDown

private theorem packetComplementDown_up (x : packetOpenComplement m hm h2 w P) :
    packetComplementDown m hm h2 w P (packetComplementUp m hm h2 w P x) = x := rfl

private theorem packetComplementUp_down (z : packetComplementLift m hm h2 w P) :
    packetComplementUp m hm h2 w P (packetComplementDown m hm h2 w P z) = z := by
  cases z
  rfl

private theorem packetComplementUp_val (x : packetOpenComplement m hm h2 w P) :
    (packetComplementUp m hm h2 w P x).down.val = x.val := rfl

private theorem packetComplementDown_val (z : packetComplementLift m hm h2 w P) :
    (packetComplementDown m hm h2 w P z).val = z.down.val := rfl

private theorem packetComplementHomeomorph_apply
    (x : packetOpenComplement m hm h2 w P) :
    packetComplementHomeomorph m hm h2 w P x = packetComplementUp m hm h2 w P x := rfl


end ActualPacketOpenComplement

section RelativeCircleSmoothing
universe v w

private theorem actual_normalized_complex_norm (z : ℂ) (hz : z ≠ 0) :
    ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private theorem actual_complex_normalization_contDiffAt
    (z : ℂ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : ℂ => (‖y‖⁻¹ : ℝ) • y) z := by
  have hn : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) z :=
    (contDiffAt_id : ContDiffAt ℝ ∞ (fun y : ℂ => y) z).norm ℝ hz
  exact (hn.inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

private theorem actual_relative_smooth_circle_and_fixed_homotopy
    {E : Type u} {H : Type v} {M : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (Jmodel : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold Jmodel ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    (F : C(M, Circle)) {S N : Set M}
    (hS : IsClosed S) (_hNopen : IsOpen N) (hNS : N ∈ 𝓝ˢ S)
    (hFN : ContMDiffOn Jmodel 𝓘(ℝ, ℂ) ∞ (fun x : M => (F x : ℂ)) N) :
    ∃ a : C(M, ℂ),
      ContMDiff Jmodel 𝓘(ℝ, ℂ) ∞ a ∧
      (∀ x : M, dist (a x) (F x : ℂ) < (1 / 4 : ℝ)) ∧
      EqOn a (fun x : M => (F x : ℂ)) S ∧ (∀ x : M, a x ≠ 0) ∧
      ∃ G : C(M, Circle),
        ContMDiff Jmodel (𝓡 1) ∞ G ∧
        (∀ x : M, (G x : ℂ) = (‖a x‖⁻¹ : ℝ) • a x) ∧ EqOn G F S ∧
        ∃ H : ContinuousMap.Homotopy F G,
          (∀ (t : unitInterval) (x : M),
            (H (t,x) : ℂ) =
              (‖(F x : ℂ) + (t : ℝ) • (a x - (F x : ℂ))‖⁻¹ : ℝ) •
                ((F x : ℂ) + (t : ℝ) • (a x - (F x : ℂ)))) ∧
          ∀ (t : unitInterval) (x : M), x ∈ S → H (t,x) = F x := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have hFc : Continuous (fun x : M => (F x : ℂ)) :=
    continuous_subtype_val.comp F.continuous
  obtain ⟨g,hclose,heq,_hsupp⟩ :=
    hFc.exists_contMDiff_approx_and_eqOn Jmodel (⊤ : ℕ∞)
      (continuous_const : Continuous (fun _ : M => (1 / 4 : ℝ)))
      (fun _ => by norm_num) hS hNS hFN
  let a : C(M, ℂ) := ⟨g,g.contMDiff.continuous⟩
  have hgnz (x : M) : g x ≠ 0 := by
    intro hx
    have h := hclose x
    rw [hx, dist_zero_left, Circle.norm_coe] at h
    norm_num at h
  let V : M → ℂ := fun x => (‖g x‖⁻¹ : ℝ) • g x
  have hVsphere (x : M) : V x ∈ Metric.sphere (0 : ℂ) 1 :=
    _root_.mem_sphere_zero_iff_norm.mpr (actual_normalized_complex_norm (g x) (hgnz x))
  have hVsm : ContMDiff Jmodel 𝓘(ℝ, ℂ) ∞ V := by
    intro x
    exact (actual_complex_normalization_contDiffAt (g x) (hgnz x)).comp_contMDiffAt
      (g.contMDiff x)
  let Gfun : M → Circle := fun x => ⟨V x,hVsphere x⟩
  have hGsm : ContMDiff Jmodel (𝓡 1) ∞ Gfun :=
    hVsm.codRestrict_sphere hVsphere
  let G : C(M, Circle) := ⟨Gfun,hGsm.continuous⟩
  have hGfixed : EqOn G F S := by
    intro x hx
    apply Circle.ext
    change (‖g x‖⁻¹ : ℝ) • g x = (F x : ℂ)
    rw [heq hx, Circle.norm_coe, inv_one, one_smul]
  -- Literal affine interpolation; its distance to the unit vector remains <1/4.
  let A : unitInterval × M → ℂ := fun p =>
    (F p.2 : ℂ) + (p.1 : ℝ) • (g p.2 - (F p.2 : ℂ))
  have hAcont : Continuous A :=
    (hFc.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((g.contMDiff.continuous.comp continuous_snd).sub (hFc.comp continuous_snd)))
  have hAclose (p : unitInterval × M) :
      ‖A p - (F p.2 : ℂ)‖ < (1 / 4 : ℝ) := by
    have he : A p - (F p.2 : ℂ) =
        (p.1 : ℝ) • (g p.2 - (F p.2 : ℂ)) := by
      dsimp only [A]
      abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
    calc
      (p.1 : ℝ) * ‖g p.2 - (F p.2 : ℂ)‖ ≤ 1 * ‖g p.2 - (F p.2 : ℂ)‖ :=
        mul_le_mul_of_nonneg_right p.1.property.2 (norm_nonneg _)
      _ = ‖g p.2 - (F p.2 : ℂ)‖ := one_mul _
      _ < (1 / 4 : ℝ) := by simpa only [dist_eq_norm] using hclose p.2
  have hAnz (p : unitInterval × M) : A p ≠ 0 := by
    intro hp
    have h := hAclose p
    rw [hp, zero_sub, norm_neg, Circle.norm_coe] at h
    norm_num at h
  have hAnorm (p : unitInterval × M) :
      (‖A p‖⁻¹ : ℝ) • A p ∈ Metric.sphere (0 : ℂ) 1 :=
    _root_.mem_sphere_zero_iff_norm.mpr (actual_normalized_complex_norm (A p) (hAnz p))
  have hHc : Continuous (fun p : unitInterval × M => (‖A p‖⁻¹ : ℝ) • A p) :=
    ((hAcont.norm).inv₀ (fun p => norm_ne_zero_iff.mpr (hAnz p))).smul hAcont
  let Hfun : unitInterval × M → Circle := fun p =>
    ⟨(‖A p‖⁻¹ : ℝ) • A p,hAnorm p⟩
  have hHfun : Continuous Hfun := hHc.subtype_mk _
  have hA0 (x : M) : A (0,x) = (F x : ℂ) := by
    change (F x : ℂ) + (0 : ℝ) • (g x - (F x : ℂ)) = (F x : ℂ)
    simp only [zero_smul, add_zero]
  have hA1 (x : M) : A (1,x) = g x := by
    change (F x : ℂ) + (1 : ℝ) • (g x - (F x : ℂ)) = g x
    simp only [one_smul]
    abel
  let H : ContinuousMap.Homotopy F G :=
    { toFun := Hfun
      continuous_toFun := hHfun
      map_zero_left := by
        intro x
        apply Circle.ext
        change (‖A (0,x)‖⁻¹ : ℝ) • A (0,x) = (F x : ℂ)
        rw [hA0, Circle.norm_coe, inv_one, one_smul]
      map_one_left := by
        intro x
        apply Circle.ext
        change (‖A (1,x)‖⁻¹ : ℝ) • A (1,x) = (‖g x‖⁻¹ : ℝ) • g x
        rw [hA1] }
  refine ⟨a,g.contMDiff,hclose,heq,hgnz,G,hGsm,(fun _ => rfl),hGfixed,H,?_,?_⟩
  · intro t x
    rfl
  · intro t x hx
    apply Circle.ext
    change (‖A (t,x)‖⁻¹ : ℝ) • A (t,x) = (F x : ℂ)
    have hAfixed : A (t,x) = (F x : ℂ) := by
      dsimp only [A]
      rw [heq hx, sub_self, smul_zero, add_zero]
    rw [hAfixed, Circle.norm_coe, inv_one, one_smul]


end RelativeCircleSmoothing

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


/-- Compactness of the actual bounded normal relation; no compact-support claim. -/
private theorem actual_bounded_normal_carrier_compact
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] [CompactSpace X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (a : ℝ) :
    IsCompact ((fun z : X × SphereChart.E4 => i z.1 + z.2) ''
      {z : X × SphereChart.E4 | z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ ≤ a}) := by
  letI : ProperSpace SphereChart.E4 := FiniteDimensional.proper ℝ SphereChart.E4
  have hPn : Continuous (normalProjector X i) :=
    (actual_smooth_normal_projector_and_local_frames X i hiSmooth hiImm).1.continuous
  have hFixed (p : X) (v : SphereChart.E4) :
      v ∈ normalPlane X i p ↔ normalProjector X i p v = v := by
    change v ∈ normalPlane X i p ↔ (normalPlane X i p).starProjection v = v
    exact (normalPlane X i p).starProjection_eq_self_iff.symm
  have hSet : {z : X × SphereChart.E4 | z.2 ∈ normalPlane X i z.1} =
      {z : X × SphereChart.E4 | normalProjector X i z.1 z.2 = z.2} := by
    ext z
    exact hFixed z.1 z.2
  have hRel : IsClosed {z : X × SphereChart.E4 | z.2 ∈ normalPlane X i z.1} := by
    rw [hSet]
    exact isClosed_eq ((hPn.comp continuous_fst).clm_apply continuous_snd) continuous_snd
  have hClosed : IsClosed {z : X × SphereChart.E4 |
      z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ ≤ a} :=
    hRel.inter (isClosed_le continuous_snd.norm continuous_const)
  have hSubset : {z : X × SphereChart.E4 |
      z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ ≤ a} ⊆
      (Set.univ : Set X) ×ˢ Metric.closedBall (0 : SphereChart.E4) a := by
    intro z hz
    exact ⟨Set.mem_univ z.1,by simpa only [Metric.mem_closedBall,dist_zero_right] using hz.2⟩
  have hSource := ((isCompact_univ : IsCompact (Set.univ : Set X)).prod
    (isCompact_closedBall (0 : SphereChart.E4) a)).of_isClosed_subset hClosed hSubset
  exact hSource.image ((hiSmooth.continuous.comp continuous_fst).add continuous_snd)

/-- The actual returned polar circle map is smooth on the larger punctured tube.
All hypotheses below are discharged from ONE actual parent in the public body. -/
private theorem actual_polar_complex_smooth_near
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (K : Set SphereChart.E4) (hClosedK : IsClosed K)
    (hRange : Set.range i ⊆ K) (epsilon : ℝ) (hEpsilon : 0 < epsilon)
    (U : TopologicalSpace.Opens SphereChart.E4)
    (H : {z : normalTotalSpace X i // ‖z.val.2‖ < epsilon} ≃ₜ U)
    (hPi : ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞
      (fun y : U => (H.symm y).val.val.1))
    (hNu : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞
      (fun y : U => (H.symm y).val.val.2))
    (hCoordinates : ∀ y : U,
      (H.symm y).val.val.2 ∈ normalPlane X i (H.symm y).val.val.1 ∧
      ‖(H.symm y).val.val.2‖ < epsilon ∧
      i (H.symm y).val.val.1 + (H.symm y).val.val.2 = y.val)
    (nuSeed tauSeed : X → SphereChart.E4)
    (hNuSeed : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuSeed)
    (hTauSeed : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tauSeed)
    (psi : C(unitNormalTotalSpace X i,Circle))
    (hPsi : ∀ v : unitNormalTotalSpace X i, (psi v : ℂ) =
      Complex.mk ⟪nuSeed v.val.1,v.val.2⟫_ℝ ⟪tauSeed v.val.1,v.val.2⟫_ℝ)
    (PsiPolar : C(ULift.{u} {x : SphereChart.E4 // x ∉ K},Circle))
    (Ejoint : C(Set.Ioo (0 : ℝ) epsilon × unitNormalTotalSpace X i,
      ULift.{u} {x : SphereChart.E4 // x ∉ K}))
    (hEjoint : ∀ rv, (Ejoint rv).down.val = i rv.2.val.1 + (rv.1 : ℝ) • rv.2.val.2)
    (hNear : ∀ rv, (rv.1 : ℝ) < epsilon / 4 → PsiPolar (Ejoint rv) = psi rv.2) :
    let O : TopologicalSpace.Opens SphereChart.E4 := ⟨Kᶜ,hClosedK.isOpen_compl⟩
    let N : Set O := {x | ∃ hx : x.val ∈ U,
      ‖(H.symm ⟨x.val,hx⟩).val.val.2‖ < epsilon / 4}
    IsOpen N ∧ ContMDiffOn 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
      (fun x : O => (PsiPolar (ULift.up x) : ℂ)) N := by
  dsimp only
  let O : TopologicalSpace.Opens SphereChart.E4 := ⟨Kᶜ,hClosedK.isOpen_compl⟩
  let piTube : U → X := fun y => (H.symm y).val.val.1
  let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
  let Uo : TopologicalSpace.Opens O :=
    ⟨{x : O | x.val ∈ U},U.isOpen.preimage continuous_subtype_val⟩
  let jU : Uo → U := fun x => ⟨x.val.val,x.property⟩
  have hValO : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞
      (Subtype.val : O → SphereChart.E4) := contMDiff_subtype_val
  have hValUo : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞
      (Subtype.val : Uo → O) := contMDiff_subtype_val
  have hjAmbient : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞
      (Subtype.val ∘ jU) := hValO.comp hValUo
  have hj : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ jU :=
    (ContMDiff.subtypeVal_comp_iff U jU).mp hjAmbient
  have hPiJ : ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ (piTube ∘ jU) := hPi.comp hj
  have hNuJ : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ (nuTube ∘ jU) :=
    hNu.comp hj
  have hNuNZ (x : Uo) : nuTube (jU x) ≠ 0 := by
    intro hz
    apply x.val.property
    apply hRange
    refine ⟨piTube (jU x),?_⟩
    have h := (hCoordinates (jU x)).2.2
    change i (piTube (jU x)) + nuTube (jU x) = x.val.val at h
    simpa only [hz,add_zero] using h
  let n : Uo → SphereChart.E4 := fun x => ‖nuTube (jU x)‖⁻¹ • nuTube (jU x)
  have hNSmooth : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ n := by
    intro x
    have hAt : ContDiffAt ℝ ∞
        (fun v : SphereChart.E4 => ‖v‖⁻¹ • v) (nuTube (jU x)) :=
      (((contDiffAt_id : ContDiffAt ℝ ∞ (fun v : SphereChart.E4 => v)
        (nuTube (jU x))).norm ℝ (hNuNZ x)).inv
          (norm_ne_zero_iff.mpr (hNuNZ x))).smul contDiffAt_id
    exact hAt.comp_contMDiffAt (f := nuTube ∘ jU) (x := x) (hNuJ x)
  have hReal : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℝ) ∞
      (fun x : Uo => ⟪nuSeed (piTube (jU x)),n x⟫_ℝ) :=
    (contDiff_inner : ContDiff ℝ ∞ (fun p : SphereChart.E4 × SphereChart.E4 =>
      ⟪p.1,p.2⟫_ℝ)).comp_contMDiff ((hNuSeed.comp hPiJ).prodMk_space hNSmooth)
  have hImag : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℝ) ∞
      (fun x : Uo => ⟪tauSeed (piTube (jU x)),n x⟫_ℝ) :=
    (contDiff_inner : ContDiff ℝ ∞ (fun p : SphereChart.E4 × SphereChart.E4 =>
      ⟪p.1,p.2⟫_ℝ)).comp_contMDiff ((hTauSeed.comp hPiJ).prodMk_space hNSmooth)
  let phase : Uo → ℂ := fun x =>
    Complex.mk ⟪nuSeed (piTube (jU x)),n x⟫_ℝ ⟪tauSeed (piTube (jU x)),n x⟫_ℝ
  have hPhase : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞ phase := by
    have h := Complex.equivRealProdCLM.symm.contDiff.comp_contMDiff
      (hReal.prodMk_space hImag)
    convert h using 1
    funext x
    simp only [phase,Function.comp_apply,Complex.equivRealProdCLM_symm_apply,Complex.mk_eq_add_mul_I]
  have hEqNear (x : Uo) (hr : ‖nuTube (jU x)‖ < epsilon / 4) :
      (PsiPolar (ULift.up x.val) : ℂ) = phase x := by
    have hQuarter : epsilon / 4 < epsilon := by linarith
    let r : Set.Ioo (0 : ℝ) epsilon :=
      ⟨‖nuTube (jU x)‖,norm_pos_iff.mpr (hNuNZ x),lt_trans hr hQuarter⟩
    let v : unitNormalTotalSpace X i :=
      ⟨(piTube (jU x),n x),
        (normalPlane X i (piTube (jU x))).smul_mem _ (hCoordinates (jU x)).1,
        norm_smul_inv_norm (𝕜 := ℝ) (hNuNZ x)⟩
    have hRadial : Ejoint (r,v) = ULift.up x.val := by
      apply ULift.ext
      apply Subtype.ext
      rw [hEjoint (r,v)]
      change i (piTube (jU x)) + ‖nuTube (jU x)‖ •
        (‖nuTube (jU x)‖⁻¹ • nuTube (jU x)) = x.val.val
      rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (hNuNZ x))]
      exact (hCoordinates (jU x)).2.2
    rw [← hRadial,hNear (r,v) hr,hPsi v]
  let V : Set Uo := {x | ‖nuTube (jU x)‖ < epsilon / 4}
  have hVopen : IsOpen V := isOpen_Iio.preimage hNuJ.continuous.norm
  let N : Set O := {x | ∃ hx : x.val ∈ U,
    ‖nuTube ⟨x.val,hx⟩‖ < epsilon / 4}
  have hNimage : N = Subtype.val '' V := by
    ext x
    constructor
    · rintro ⟨hx,hr⟩
      exact ⟨⟨x,hx⟩,hr,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
  have hNopen : IsOpen N := by
    rw [hNimage]
    exact Uo.isOpen.isOpenMap_subtype_val V hVopen
  refine ⟨hNopen,?_⟩
  intro x hx
  rcases hx with ⟨hxU,hr⟩
  let xU : Uo := ⟨x,hxU⟩
  have hEventually : ∀ᶠ y : Uo in 𝓝 xU, y ∈ V := hVopen.mem_nhds hr
  have hEq : (fun y : Uo => (PsiPolar (ULift.up y.val) : ℂ)) =ᶠ[𝓝 xU] phase :=
    hEventually.mono (fun y hy => hEqNear y hy)
  have hAtU : ContMDiffAt 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
      (fun y : Uo => (PsiPolar (ULift.up y.val) : ℂ)) xU :=
    (hPhase xU).congr_of_eventuallyEq hEq
  have hAtO : ContMDiffAt 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
      (fun y : O => (PsiPolar (ULift.up y) : ℂ)) x :=
    (contMDiffAt_subtype_iff (U := Uo)
      (f := fun y : O => (PsiPolar (ULift.up y) : ℂ)) (x := xU)).mp hAtU
  exact hAtO.contMDiffWithinAt

/-- Full original packet payload and an actual globally smooth relative polar circle map. -/
theorem ball_safe_packet_actual_smooth_polar_circle :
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
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2
            ) ∧
          ∃ hClosedK : IsClosed P.K,
          let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
          let Csmall : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 8}
          let S : Set O := {x | x.val ∈ Csmall}
          let N : Set O := {x | ∃ hx : x.val ∈ (T '' D),
            ‖nuTube ⟨x.val,hx⟩‖ < epsilonTube / 4}
          IsCompact Csmall ∧ IsClosed Csmall ∧ Csmall ⊆ (T '' D) ∧
          IsClosed S ∧ IsOpen N ∧ S ⊆ N ∧ N ∈ 𝓝ˢ S ∧
          ContMDiffOn 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
            (fun x : O => (PsiPolar (ULift.up x) : ℂ)) N ∧
          ∃ a : C(O,ℂ),
            ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞ a ∧
            (∀ x : O, dist (a x) (PsiPolar (ULift.up x) : ℂ) < (1/4 : ℝ)) ∧
            EqOn a (fun x : O => (PsiPolar (ULift.up x) : ℂ)) S ∧
            (∀ x : O, a x ≠ 0) ∧
          ∃ PsiSmooth : C(Z,Circle),
            ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
              (fun x : O => PsiSmooth (ULift.up x)) ∧
            (∀ x : O, (PsiSmooth (ULift.up x) : ℂ) = (‖a x‖⁻¹ : ℝ) • a x) ∧
            (∀ x : O, x ∈ S → PsiSmooth (ULift.up x) = PsiPolar (ULift.up x)) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 8 → PsiSmooth (Ejoint rv) = psi rv.2) ∧
          ∃ homSmooth : ContinuousMap.Homotopy PsiPolar PsiSmooth,
            (∀ sx : I × Z, (homSmooth sx : ℂ) =
              (‖(PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ))‖⁻¹ : ℝ) •
                ((PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ)))) ∧
            ∀ (t : I) (x : Z), x.down ∈ S → homSmooth (t,x) = PsiPolar x
) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
      hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
      epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
      hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,
      E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
      sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,
      unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,
      Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,
      hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,
      Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi⟩ :=
    Task0304ActualPacketPolarCircleGerm.ball_safe_packet_actual_polar_circle_germ
      e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  letI : CompactSpace P.Sigma := actual_packet_compactSigma m hm h2 w P
  let hClosedK : IsClosed P.K := packet_K_isClosed m hm h2 w P
  let O := packetOpenComplement m hm h2 w P
  letI : IsManifold 𝓘(ℝ,SphereChart.E4) ∞ O := packetOpenComplement_isManifold m hm h2 w P
  letI : T2Space O := packetOpenComplement_t2 m hm h2 w P
  letI : SigmaCompactSpace O := packetOpenComplement_sigmaCompact m hm h2 w P
  let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
  let Nt := normalTotalSpace P.Sigma P.iSigma
  let T : Nt → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
  let D : Set Nt := {z | ‖z.val.2‖ < epsilonTube}
  let tubeSet : Set SphereChart.E4 := T '' D
  let U : TopologicalSpace.Opens SphereChart.E4 := ⟨tubeSet,hU⟩
  let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
  let Csmall : Set SphereChart.E4 :=
    (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
      {z : P.Sigma × SphereChart.E4 |
        z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 8}
  let S : Set O := {x | x.val ∈ Csmall}
  let N : Set O := {x | ∃ hx : x.val ∈ tubeSet,
    ‖nuTube ⟨x.val,hx⟩‖ < epsilonTube / 4}
  have hCcompact : IsCompact Csmall :=
    actual_bounded_normal_carrier_compact P.Sigma P.iSigma hiSmooth hiImm (epsilonTube/8)
  have hCclosed : IsClosed Csmall := hCcompact.isClosed
  have hCsubset : Csmall ⊆ tubeSet := by
    rintro y ⟨z,hz,rfl⟩
    let n : Nt := ⟨z,hz.1⟩
    refine ⟨n,?_,rfl⟩
    change ‖z.2‖ < epsilonTube
    linarith [hz.2]
  have hSclosed : IsClosed S := hCclosed.preimage continuous_subtype_val
  obtain ⟨hNopen,hNearSmooth⟩ := actual_polar_complex_smooth_near
    P.Sigma P.iSigma P.K hClosedK (actual_packet_range_iSigma_subset_K m hm h2 w P)
    epsilonTube hEpsilonTube U H hPi hNu hCoordinates sInfinity
    (fun p => quarterTurn p (sInfinity p)) hsInfinity hTauSmooth psi hPsi
    PsiPolar Ejoint hJointFormula hNearPsi
  have hSN : S ⊆ N := by
    intro x hx
    rcases hx with ⟨z,hz,hzEq⟩
    let n : Nt := ⟨z,hz.1⟩
    have hn : ‖n.val.2‖ < epsilonTube := by
      change ‖z.2‖ < epsilonTube
      linarith [hz.2]
    let zd : D := ⟨n,hn⟩
    have hPoint : (H zd).val = x.val := by
      have hFwd := hForward zd
      change (H zd).val = P.iSigma z.1 + z.2 at hFwd
      exact hFwd.trans hzEq
    have hxU : x.val ∈ tubeSet := by
      rw [← hPoint]
      exact (H zd).property
    refine ⟨hxU,?_⟩
    have hY : (⟨x.val,hxU⟩ : U) = H zd := Subtype.ext hPoint.symm
    have hVector : nuTube ⟨x.val,hxU⟩ = z.2 := by
      change (H.symm (⟨x.val,hxU⟩ : U)).val.val.2 = z.2
      rw [hY,H.symm_apply_apply]
    rw [hVector]
    linarith [hz.2]
  have hNS : N ∈ 𝓝ˢ S := hNopen.mem_nhdsSet.mpr hSN
  let upC : C(O,Z) := packetComplementUp m hm h2 w P
  let downC : C(Z,O) := packetComplementDown m hm h2 w P
  let Fcircle : C(O,Circle) := PsiPolar.comp upC
  obtain ⟨a,haSmooth,haClose,haEq,haNZ,k,hkSmooth,hkNorm,hkEq,
      homO,hHomFormula,hHomFix⟩ :=
    actual_relative_smooth_circle_and_fixed_homotopy 𝓘(ℝ,SphereChart.E4)
      Fcircle hSclosed hNopen hNS hNearSmooth
  let PsiSmooth : C(Z,Circle) := k.comp downC
  have hPsiUp (x : O) : PsiSmooth (ULift.up x) = k x := rfl
  have hPsiSmooth : ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
      (fun x : O => PsiSmooth (ULift.up x)) := by
    have hEq : (fun x : O => PsiSmooth (ULift.up x)) = (k : O → Circle) :=
      funext hPsiUp
    rw [hEq]
    exact hkSmooth
  have hPsiNorm : ∀ x : O, (PsiSmooth (ULift.up x) : ℂ) = (‖a x‖⁻¹ : ℝ) • a x := by
    intro x
    rw [hPsiUp]
    exact hkNorm x
  have hPsiEq : ∀ x : O, x ∈ S → PsiSmooth (ULift.up x) = PsiPolar (ULift.up x) := by
    intro x hx
    rw [hPsiUp]
    exact hkEq hx
  have hFdown (x : Z) : Fcircle (downC x) = PsiPolar x :=
    congrArg PsiPolar (packetComplementUp_down m hm h2 w P x)
  have hSmallS (rv : Set.Ioo (0 : ℝ) epsilonTube × unitNormalTotalSpace P.Sigma P.iSigma)
      (hr : (rv.1 : ℝ) ≤ epsilonTube/8) : (Ejoint rv).down ∈ S := by
    change (Ejoint rv).down.val ∈ Csmall
    refine ⟨(rv.2.val.1,(rv.1 : ℝ) • rv.2.val.2),?_,?_⟩
    · constructor
      · exact (normalPlane P.Sigma P.iSigma rv.2.val.1).smul_mem _ rv.2.property.1
      · rw [norm_smul,Real.norm_of_nonneg (le_of_lt rv.1.property.1),rv.2.property.2,mul_one]
        exact hr
    · exact (hJointFormula rv).symm
  have hNearSmoothPsi : ∀ rv : Set.Ioo (0 : ℝ) epsilonTube ×
      unitNormalTotalSpace P.Sigma P.iSigma,
      (rv.1 : ℝ) < epsilonTube/8 → PsiSmooth (Ejoint rv) = psi rv.2 := by
    intro rv hr
    have hxS := hSmallS rv (le_of_lt hr)
    have hrQuarter : (rv.1 : ℝ) < epsilonTube/4 := by linarith
    calc
      PsiSmooth (Ejoint rv) = k (downC (Ejoint rv)) := rfl
      _ = Fcircle (downC (Ejoint rv)) := hkEq hxS
      _ = PsiPolar (Ejoint rv) := hFdown (Ejoint rv)
      _ = psi rv.2 := hNearPsi rv hrQuarter
  let homSmooth : ContinuousMap.Homotopy PsiPolar PsiSmooth :=
    { toFun := fun sx => homO (sx.1,downC sx.2)
      continuous_toFun := homO.continuous.comp
        (continuous_fst.prodMk (downC.continuous.comp continuous_snd))
      map_zero_left := by
        intro x
        calc
          homO (0,downC x) = Fcircle (downC x) := homO.apply_zero (downC x)
          _ = PsiPolar x := hFdown x
      map_one_left := by
        intro x
        exact homO.apply_one (downC x) }
  have hHomLiteral : ∀ sx : I × Z, (homSmooth sx : ℂ) =
      (‖(PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
          (a sx.2.down - (PsiPolar sx.2 : ℂ))‖⁻¹ : ℝ) •
        ((PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
          (a sx.2.down - (PsiPolar sx.2 : ℂ))) := by
    intro sx
    change (homO (sx.1,downC sx.2) : ℂ) =
      (‖(PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
          (a (downC sx.2) - (PsiPolar sx.2 : ℂ))‖⁻¹ : ℝ) •
        ((PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
          (a (downC sx.2) - (PsiPolar sx.2 : ℂ)))
    simpa only [hFdown] using hHomFormula sx.1 (downC sx.2)
  have hHomFixed : ∀ (t : I) (x : Z), x.down ∈ S → homSmooth (t,x) = PsiPolar x := by
    intro t x hx
    change homO (t,downC x) = PsiPolar x
    exact (hHomFix t (downC x) hx).trans (hFdown x)
  exact ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
    hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
    epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
    hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,
    E,hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,
    sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,
    unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,
    Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,
    hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,
    Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,
    hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,
    a,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hPsiEq,hNearSmoothPsi,
    homSmooth,hHomLiteral,hHomFixed⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothPolarCircle
