import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.SmoothBallTestsDetectTheWholeExactComponentOfTheFreeWeakNeumannProjection

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Jet := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev ball := Metric.ball (0 : Space) 1
private abbrev closedBall := Metric.closedBall (0 : Space) 1
private abbrev ballMeasure := (volume : Measure Space).restrict ball
private abbrev JetL2 := Lp Jet 2 ballMeasure
private abbrev ValueL2 := Lp Space 2 ballMeasure

local instance : IsFiniteMeasure ballMeasure :=
  isFiniteMeasure_restrict.mpr <|
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : Space) 1).measure_lt_top).ne

private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)

private abbrev gradient (f : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (axis i))

private abbrev firstJet (b : Space → Space) (p : Space) : Jet :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i)))

private abbrev GradientJets : Set JetL2 :=
  {z | ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ (⇑z =ᵐ[ballMeasure] firstJet (gradient f))}

private abbrev SmoothApproximation : Prop :=
  ∀ f : Space → ℝ, ContDiff ℝ 1 f → ∀ ε : ℝ, 0 < ε →
    ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧
      ∀ p ∈ closedBall, ‖fderiv ℝ g p - fderiv ℝ f p‖ < ε

private abbrev valueMap : Jet →L[ℝ] Space :=
  PiLp.proj 2 (fun _ : Fin 4 => Space) 0

private abbrev valueSlot : JetL2 →L[ℝ] ValueL2 :=
  valueMap.compLpL 2 ballMeasure

private abbrev test (f : Space → ℝ) (z : JetL2) : ℝ :=
  ∫ p, fderiv ℝ f p (z p 0) ∂ballMeasure

private theorem gradient_riesz (f : Space → ℝ) (p : Space) :
    gradient f p = (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ f p) := by
  apply PiLp.ext
  intro i
  let v := (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ f p)
  change fderiv ℝ f p (axis i) = v i
  have h := congrArg (fun D : Space →L[ℝ] ℝ => D (axis i))
    ((InnerProductSpace.toDual ℝ Space).apply_symm_apply (fderiv ℝ f p))
  change ⟪v, axis i⟫_ℝ = fderiv ℝ f p (axis i) at h
  simpa [axis, EuclideanSpace.inner_single_right] using h.symm

/-- On the open ball, the value slot pairs with the actual gradient in L². -/
private theorem gradient_pairing (f : Space → ℝ) (hf : ContDiff ℝ 1 f) :
    ∃ a : ValueL2, (⇑a =ᵐ[ballMeasure] gradient f) ∧
      ∀ z : JetL2, Integrable (fun p => fderiv ℝ f p (z p 0)) ballMeasure ∧
        test f z = ⟪a, valueSlot z⟫_ℝ := by
  have hgc : Continuous (gradient f) := by
    convert (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      (hf.continuous_fderiv (by simp)) using 1
    exact funext (gradient_riesz f)
  have hgm : MemLp (gradient f) 2 ballMeasure := by
    refine (memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable).2 ?_
    exact ((hgc.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space) 1)).mono_set Metric.ball_subset_closedBall
  let a : ValueL2 := hgm.toLp (gradient f)
  refine ⟨a, hgm.coeFn_toLp, fun z => ?_⟩
  have hPointwise :
      (fun p => ⟪a p, valueSlot z p⟫_ℝ) =ᵐ[ballMeasure]
        fun p => fderiv ℝ f p (z p 0) := by
    filter_upwards [hgm.coeFn_toLp, valueMap.coeFn_compLpL z] with p ha hz
    have hza : valueSlot z p = z p 0 := hz
    rw [ha, hza, gradient_riesz]
    exact InnerProductSpace.toDual_symm_apply
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) a (valueSlot z)).congr hPointwise,
    by rw [L2.inner_def]; exact integral_congr_ae hPointwise.symm⟩

private theorem test_slot_sub (f : Space → ℝ) (z w : JetL2) :
    test f (z - w) =
      ∫ p, fderiv ℝ f p (z p 0 - w p 0) ∂ballMeasure := by
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub z w] with p hp
  change fderiv ℝ f p ((z - w) p 0) = _
  have hp' : (z - w) p = z p - w p := hp
  rw [hp', PiLp.sub_apply]

/-- The derivative approximation controls the error against the L¹ value slot. -/
private theorem extend_smooth_tests (hApprox : SmoothApproximation) (z : JetL2)
    (hSmooth : ∀ g : Space → ℝ, ContDiff ℝ ∞ g → test g z = 0)
    (f : Space → ℝ) (hf : ContDiff ℝ 1 f) : test f z = 0 := by
  have hSlot : MemLp (fun p => z p 0) 2 ballMeasure :=
    (memLp_congr_ae (valueMap.coeFn_compLpL z)).mp (Lp.memLp (valueSlot z))
  have hL1 : Integrable (fun p => ‖z p 0‖) ballMeasure :=
    (memLp_one_iff_integrable.mp (hSlot.mono_exponent
      (by norm_num : (1 : ℝ≥0∞) ≤ 2))).norm
  let C : ℝ := ∫ p, ‖z p 0‖ ∂ballMeasure
  have hC : 0 ≤ C := integral_nonneg (fun p => norm_nonneg _)
  by_contra hNonzero
  have hNorm : 0 < ‖test f z‖ := norm_pos_iff.mpr hNonzero
  let ε : ℝ := ‖test f z‖ / (C + 1)
  have hDen : 0 < C + 1 := by linarith
  have hε : 0 < ε := div_pos hNorm hDen
  obtain ⟨g, hg, hClose⟩ := hApprox f hf ε hε
  obtain ⟨_, _, hfPair⟩ := gradient_pairing f hf
  obtain ⟨_, _, hgPair⟩ := gradient_pairing g (hg.of_le (by simp))
  have hDiff :
      test g z - test f z =
        ∫ p, (fderiv ℝ g p - fderiv ℝ f p) (z p 0) ∂ballMeasure := by
    simp only [test, sub_apply, integral_sub (hgPair z).1 (hfPair z).1]
  have hBound : ‖test g z - test f z‖ ≤ ε * C := by
    rw [hDiff, show ε * C = (∫ p, ε * ‖z p 0‖ ∂ballMeasure) from
      (integral_const_mul ε _).symm]
    apply norm_integral_le_of_norm_le (hL1.const_mul ε)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Space)) measurableSet_ball]
      with p hp
    have hApproxP := (hClose p (Metric.ball_subset_closedBall hp)).le
    exact ((fderiv ℝ g p - fderiv ℝ f p).le_opNorm (z p 0)).trans
      (mul_le_mul_of_nonneg_right hApproxP (norm_nonneg _))
  rw [hSmooth g hg, zero_sub, norm_neg] at hBound
  have hStrict : ε * C < ‖test f z‖ := calc
    ε * C < ε * (C + 1) := mul_lt_mul_of_pos_left (by linarith) hε
    _ = ‖test f z‖ := div_mul_cancel₀ _ hDen.ne'
  exact (not_lt_of_ge hBound) hStrict

/-- Orthogonality on represented gradient jets extends to their closure. -/
private theorem value_vanishes_in_gradient_closure (G : Submodule ℝ JetL2)
    (hG : (G : Set JetL2) ⊆ GradientJets) (r : JetL2)
    (hr : r ∈ closure (G : Set JetL2))
    (hTest : ∀ f : Space → ℝ, ContDiff ℝ 1 f → test f r = 0) :
    ∀ᵐ p ∂ballMeasure, r p 0 = 0 := by
  have hClosed : IsClosed {w : JetL2 | ⟪valueSlot w, valueSlot r⟫_ℝ = 0} :=
    isClosed_eq (valueSlot.continuous.inner continuous_const) continuous_const
  have hDense : (G : Set JetL2) ⊆ {w : JetL2 | ⟪valueSlot w, valueSlot r⟫_ℝ = 0} := by
    intro w hw
    obtain ⟨f, hf, hRep⟩ := hG hw
    obtain ⟨a, ha, hPair⟩ := gradient_pairing f (hf.of_le (by norm_num))
    have hValue : valueSlot w = a := by
      apply Lp.ext
      filter_upwards [valueMap.coeFn_compLpL w, hRep, ha] with p hp hw' ha'
      have hp' : valueSlot w p = w p 0 := hp
      have ha'' : a p = gradient f p := ha'
      change valueSlot w p = a p
      rw [hp', hw', ha'']
      rfl
    change ⟪valueSlot w, valueSlot r⟫_ℝ = 0
    rw [hValue, ← (hPair r).2]
    exact hTest f (hf.of_le (by norm_num))
  have hSelf : ⟪valueSlot r, valueSlot r⟫_ℝ = 0 := closure_minimal hDense hClosed hr
  have hZero : valueSlot r = 0 := inner_self_eq_zero.mp hSelf
  filter_upwards [valueMap.coeFn_compLpL r, Lp.coeFn_zero Space 2 ballMeasure] with p hp hz
  have hp' : valueSlot r p = r p 0 := hp
  rw [hZero, hz] at hp'
  exact hp'.symm

theorem the_weak_neumann_equation_identifies_the_entire_gradient_jet_on_the_free_closed_space :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let A := {z : H | ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))}
    (∀ f : E → ℝ, ContDiff ℝ 1 f → ∀ ε : ℝ, 0 < ε →
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
        ∀ p ∈ Metric.closedBall (0 : E) 1, ‖fderiv ℝ g p - fderiv ℝ f p‖ < ε) →
    (∀ z ∈ closure Z, (∀ᵐ p ∂μ, z p 0 = 0) → z = 0) →
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ A →
      Set.range R = closure (G : Set H) →
      (∀ z ∈ closure (W : Set H), ∀ u : E → ℝ, ContDiff ℝ ∞ u →
        (∫ p, fderiv ℝ u p (z p 0 - (R z) p 0) ∂μ) = 0) →
      (∀ z ∈ closure (W : Set H), ∀ w ∈ closure (G : Set H),
        R z = w ↔ ∀ f : E → ℝ, ContDiff ℝ ∞ f →
          (∫ p, fderiv ℝ f p (z p 0 - w p 0) ∂μ) = 0) ∧
      (∀ z ∈ closure (W : Set H), R z = 0 ↔
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → (∫ p, fderiv ℝ f p (z p 0) ∂μ) = 0) ∧
      ∀ z ∈ closure (W : Set H), ∀ f : E → ℝ, ContDiff ℝ 1 f →
        (∫ p, fderiv ℝ f p (z p 0 - (R z) p 0) ∂μ) = 0 := by
  dsimp only
  intro hApprox hFaith W G R hW hGW hG hRange hWeak
  have hProjected (z : JetL2) : R z ∈ closure (G : Set JetL2) :=
    hRange ▸ Set.mem_range_self z
  have hContained : closure (G : Set JetL2) ⊆ closure (W : Set JetL2) :=
    closure_mono hGW
  have hSmoothProjected (z : JetL2) (hz : z ∈ closure (W : Set JetL2))
      (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) : test f (z - R z) = 0 :=
    (test_slot_sub f z (R z)).trans (hWeak z hz f hf)
  have hUnique (z : JetL2) (hz : z ∈ closure (W : Set JetL2))
      (w : JetL2) (hw : w ∈ closure (G : Set JetL2)) :
      R z = w ↔ ∀ f : Space → ℝ, ContDiff ℝ ∞ f →
        (∫ p, fderiv ℝ f p (z p 0 - w p 0) ∂ballMeasure) = 0 := by
    constructor
    · rintro rfl
      exact hWeak z hz
    · intro hCandidate
      let r := w - R z
      have hr : r ∈ closure (G : Set JetL2) :=
        G.topologicalClosure.sub_mem (show w ∈ G.topologicalClosure from hw)
          (show R z ∈ G.topologicalClosure from hProjected z)
      have hSmooth (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) : test f r = 0 := by
        obtain ⟨a, _, hPair⟩ := gradient_pairing f (hf.of_le (by simp))
        have hEq : test f (z - R z) - test f (z - w) = test f r := by
          simp only [(hPair _).2, map_sub, inner_sub_right, r]
          ring
        rw [← hEq, hSmoothProjected z hz f hf,
          (test_slot_sub f z w).trans (hCandidate f hf), sub_zero]
      have hValue := value_vanishes_in_gradient_closure G hG r hr
        (extend_smooth_tests hApprox r hSmooth)
      have hrW := hContained hr
      rw [hW] at hrW
      exact (sub_eq_zero.mp (hFaith r hrW hValue)).symm
  refine ⟨hUnique, ?_, ?_⟩
  · intro z hz
    have hZero : (0 : JetL2) ∈ closure (G : Set JetL2) := subset_closure G.zero_mem
    refine (hUnique z hz 0 hZero).trans ?_
    have hIntegrals (f : Space → ℝ) :
        (∫ p, fderiv ℝ f p (z p 0 - (0 : JetL2) p 0) ∂ballMeasure) =
          (∫ p, fderiv ℝ f p (z p 0) ∂ballMeasure) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero Jet 2 ballMeasure] with p hp
      have hp' : (0 : JetL2) p = 0 := hp
      rw [hp', PiLp.zero_apply, sub_zero]
    simp only [hIntegrals]
  · intro z hz f hf
    exact (test_slot_sub f z (R z)).symm.trans
      (extend_smooth_tests hApprox (z - R z) (hSmoothProjected z hz) f hf)
end KnotHolonomy.ProofExecution20261113.SmoothBallTestsDetectTheWholeExactComponentOfTheFreeWeakNeumannProjection
