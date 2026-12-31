import KnotHolonomy.ProofExecution20261021.Task0304ActualLocalPathReplacement
import KnotHolonomy.ProofExecution20261021.Task0304ActualNormalComplementBasis

/-!
# Actual geometric path avoidance on the literal lifted open subspace

SOURCE_ONLY draft: no native Lean run, printer, registration, kernel check,
independent final review, or canonical adoption has been performed for this file.

For a closed physical K with genuine whole-K normal-zero charts, M221 supplies
small contractible neighborhoods in the actual ULift of an actual open V in E4.
The puncture in M221 is literally the same subset as A intersected with that
neighborhood, where A = {x | x.down.val is not in K}. Thus M219 applies to actual
paths with their original endpoints, using the literal subtype inclusion.

The generic theorem states its closedness and whole-K chart hypotheses. The
final packet theorem derives both for every original SAME ball-safe packet
from its actual compactness facts and the accepted actual normal-chart family.
No path replacement, punctured-basis, homology, or vanishing provider is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set
open scoped Manifold ContDiff Topology
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualGeometricPathAvoidance

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304ActualLocalPathReplacement
open Task0304ActualNormalComplementBasis

/-- The exact complement used by the path theorem is open in the actual ULift
of the actual physical subspace. Openness of V is unnecessary for this step. -/
theorem actual_liftedComplement_isOpen :
    ∀ (K : Set SphereChart.E4) (hK : IsClosed K)
      (V : Set SphereChart.E4),
      IsOpen {x : ULift.{u} ↥V | x.down.val ∉ K} := by
  intro K hK V
  change IsOpen ((fun x : ULift.{u} ↥V => x.down.val) ⁻¹' Kᶜ)
  exact hK.isOpen_compl.preimage
    (continuous_subtype_val.comp continuous_uliftDown)

/-- The actual geometric normal-chart basis supplies M219's exact basis on
A. The only set conversion is the commutativity of the two membership facts;
there is no change of ambient carrier, inherited topology, or puncture. -/
theorem actualPuncturedContractibleBasisA :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (K : Set SphereChart.E4) (hK : IsClosed K)
      (hCharts : ∀ y ∈ K,
        ∃ E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane),
          y ∈ E.source ∧ (E y).2 = 0 ∧
          (∀ z ∈ E.source, z ∈ K ↔ (E z).2 = 0))
      (V : Set SphereChart.E4) (hV : IsOpen V),
      PuncturedContractibleBasis
        {x : ULift.{u} ↥V | x.down.val ∉ K} := by
  intro c K hK hCharts V hV x O hO hxO
  obtain ⟨U, hUopen, hxU, hUO, hUcontract, hUpuncture⟩ :=
    exists_liftedOpenSubspace_normalComplementBasis.{u}
      c K hK hCharts V hV x O hO hxO
  refine ⟨U, hUopen, hxU, hUO, hUcontract, ?_⟩
  have hLiteral :
      ({z : ULift.{u} ↥V | z.down.val ∉ K} ∩ U) =
        U \ ((fun z : ULift.{u} ↥V => (z.down : SphereChart.E4)) ⁻¹' K) := by
    ext z
    change (z.down.val ∉ K ∧ z ∈ U) ↔ (z ∈ U ∧ z.down.val ∉ K)
    exact and_comm
  rw [hLiteral]
  exact hUpuncture

/-- Every actual path in the literal ULift of an actual open physical V,
whose original endpoints avoid K, has an actual path in the literal complement
A with the same endpoints. Its image under the literal subtype inclusion is
homotopic to the original path relative to those exact endpoints.

This is conditional only on closedness and actual whole-K normal-zero charts.
It assumes neither the desired path replacement nor its punctured-basis input.
SOURCE_ONLY: the complete proof body has not been elaborated by Lean. -/
theorem actual_geometric_path_avoidance :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (K : Set SphereChart.E4) (hK : IsClosed K)
      (hCharts : ∀ y ∈ K,
        ∃ E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane),
          y ∈ E.source ∧ (E y).2 = 0 ∧
          (∀ z ∈ E.source, z ∈ K ↔ (E z).2 = 0))
      (V : Set SphereChart.E4) (hV : IsOpen V)
      (x y : ULift.{u} ↥V)
      (hx : x.down.val ∉ K) (hy : y.down.val ∉ K) (p : Path x y),
      ∃ q : Path (⟨x, hx⟩ : {z : ULift.{u} ↥V | z.down.val ∉ K}) ⟨y, hy⟩,
        (q.map continuous_subtype_val).Homotopic p := by
  intro c K hK hCharts V hV x y hx hy p
  exact actual_path_replacement
    (actual_liftedComplement_isOpen.{u} K hK V)
    (actualPuncturedContractibleBasisA.{u} c K hK hCharts V hV) hx hy p

/-- Closedness of the literal physical set K of every SAME original packet.
The compactness fact is part of this actual packet's original postcondition;
no new compactness, closedness, embedding, or geometric provider is assumed. -/
theorem ball_safe_packet_actual_closed_K :
    ∀ (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w), IsClosed P.K := by
  intro m hm h2 w P
  have h := P.facts
  unfold ballSafePacketFacts at h
  rcases h with ⟨hBoundary,hBasis,hBasisSmooth,
    hJSmooth,hJF,hJS,hJzero,hJder,
    hUopen,hUaxis,hJinj,hDelta,hDeltaF,hDeltaS,
    hTcompact,hTU,hTembed,hAopen,hAaxis,hAT,hAembed,
    hVopen,hVaxis,hVA,hVder,
    hVgopen,hVgaxis,hVgV,hCaptureF,hCaptureS,hVgder,
    hKappa,hKappaF,hKappaS,hTau,hTauDelta,hTauF,hTauS,hTauKappa,
    hcSmooth,hcInj,hcBounds,hcSum,hcFirst,hcSecond,hcDer,hcFirstIff,hcSecondIff,
    hcFirstDer,hcSecondDer,hcFval,hcSval,hGraph,
    hHball,hHstrict,hHbefore,hHafter,hHSmooth,hHinj,hHimmersion,
    hAcompact,hFSmooth,hFembed,hFimmersion,
    hKcompact,hSigmaCompact,hiSigma,hjF,hjS,hjA,hjFvalue,hjSvalue,hjAvalue,hBall⟩
  exact hKcompact.isClosed

/-- The actual normal charts cover every point of the original P.K and have
that whole physical K as their zero set. The centre point is the literal
ULift of the given y in K, in the SAME supplied packet's Sigma. -/
theorem ball_safe_packet_actual_wholeK_normalCharts :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w),
      ∀ y ∈ P.K,
        ∃ E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane),
          y ∈ E.source ∧ (E y).2 = 0 ∧
          (∀ z ∈ E.source, z ∈ P.K ↔ (E z).2 = 0) := by
  intro e m hm h2 w P
  classical
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hTransitions⟩ :=
    ball_safe_packet_actual_positive_normal_transitions e m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  have hRange : range P.iSigma = P.K := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.down.property
    · intro hy
      exact ⟨ULift.up (⟨y,hy⟩ : ↥P.K),rfl⟩
  intro y hy
  let p : P.Sigma := ULift.up (⟨y,hy⟩ : ↥P.K)
  have hp : P.iSigma p = y := rfl
  have hyE : y ∈ (A p).E.source := by
    simpa only [hp] using (A p).ambient_source
  have hZero : ∀ z ∈ (A p).E.source,
      z ∈ P.K ↔ ((A p).E z).2 = 0 := by
    intro z hz
    simpa only [hRange] using (A p).whole_zero z hz
  exact ⟨(A p).E,hyE,(hZero y hyE).mp hy,hZero⟩

/-- Original-packet discharge of actual geometric path avoidance. All original
e, m, hm, h2, broad witnesses w, and every SAME supplied P are quantified.
Closedness and the whole-K charts are proved above from that exact P.
The open V, arbitrary lifted universe, endpoints, actual paths, and literal
subtype inclusion are precisely those in the generic geometric theorem.

SOURCE_ONLY: no kernel or canonical completion is claimed. This theorem says
nothing about a global Thom functional, relative H1 vanishing, W, or Gauss. -/
theorem ball_safe_packet_actual_geometric_path_avoidance :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w)
      (V : Set SphereChart.E4) (hV : IsOpen V)
      (x y : ULift.{u} ↥V)
      (hx : x.down.val ∉ P.K) (hy : y.down.val ∉ P.K) (p : Path x y),
      ∃ q : Path (⟨x, hx⟩ : {z : ULift.{u} ↥V | z.down.val ∉ P.K}) ⟨y, hy⟩,
        (q.map continuous_subtype_val).Homotopic p := by
  intro e c m hm h2 w P V hV x y hx hy p
  exact actual_geometric_path_avoidance.{u} c P.K
    (ball_safe_packet_actual_closed_K m hm h2 w P)
    (ball_safe_packet_actual_wholeK_normalCharts e m hm h2 w P)
    V hV x y hx hy p

end KnotHolonomy.ProofExecution20261021.Task0304ActualGeometricPathAvoidance
