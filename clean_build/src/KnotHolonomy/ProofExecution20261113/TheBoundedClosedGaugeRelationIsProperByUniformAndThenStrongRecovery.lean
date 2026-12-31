import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion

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

namespace KnotHolonomy.ProofExecution20261113.TheBoundedClosedGaugeRelationIsProperByUniformAndThenStrongRecovery

universe u

private theorem coefficientBound {U H : Type u}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : U × U →L[ℝ] (Fin 4 → Fin 4 → H))
    (a b : ℕ → U) {l : U} (ha : Tendsto a atTop (𝓝 l))
    {δ : ℝ} (hb : ∀ n, ‖b n‖ ≤ δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n i j, ‖D (a n, b n) i j‖ ≤ B := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto a ha).exists_norm_le
  have haR (n : ℕ) : ‖a n‖ ≤ R := hR (a n) (mem_range_self n)
  have hR₀ : 0 ≤ R := (norm_nonneg (a 0)).trans (haR 0)
  refine ⟨‖D‖ * max R δ, mul_nonneg (norm_nonneg D) (hR₀.trans (le_max_left _ _)), ?_⟩
  intro n i j
  calc
    ‖D (a n, b n) i j‖ ≤ ‖D (a n, b n) i‖ := norm_le_pi_norm _ j
    _ ≤ ‖D (a n, b n)‖ := norm_le_pi_norm _ i
    _ ≤ ‖D‖ * ‖(a n, b n)‖ := D.le_opNorm _
    _ ≤ ‖D‖ * max R δ :=
      mul_le_mul_of_nonneg_left (max_le_max (haR n) (hb n)) (norm_nonneg D)

private theorem recoverOutput {U X H V : Type u}
    [NormedAddCommGroup U] [NormedAddCommGroup X] [NormedAddCommGroup H]
    [NormedAddCommGroup V]
    {F : U → V} {Rot : (Fin 4 → X) × V → V} {A : Set U}
    (hF : Continuous F) (hRot : Continuous Rot)
    (hRecover : ∀ (b : ℕ → U) (y : V), (∀ n, b n ∈ A) →
      Tendsto (fun n => F (b n)) atTop (𝓝 y) →
      ∃ z ∈ A, Tendsto b atTop (𝓝 z) ∧ F z = y)
    {a b : ℕ → U} {x : ℕ → Fin 4 → X × H} {l : U} {v : Fin 4 → X}
    (ha : Tendsto a atTop (𝓝 l)) (hb : ∀ n, b n ∈ A)
    (hEq : ∀ n, F (b n) = Rot ((fun i => (x n i).1), F (a n)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hv : Tendsto (fun n i => (x (φ n) i).1) atTop (𝓝 v)) :
    ∃ z, Tendsto (b ∘ φ) atTop (𝓝 z) := by
  have hFa : Tendsto (fun n => F (a (φ n))) atTop (𝓝 (F l)) :=
    (hF.continuousAt.tendsto).comp (ha.comp hφ.tendsto_atTop)
  have hFb : Tendsto (fun n => F ((b ∘ φ) n)) atTop (𝓝 (Rot (v, F l))) := by
    simpa only [Function.comp_def, hEq] using
      (hRot.continuousAt.tendsto).comp (hv.prodMk_nhds hFa)
  obtain ⟨z, _, hz, _⟩ := hRecover (b ∘ φ) _ (fun n => hb (φ n)) hFb
  exact ⟨z, hz⟩

private theorem recoverLift {U X H V : Type u}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V]
    {S : Set (X × H)} {Z : Set H} {M : X × H →L[ℝ] H →L[ℝ] H}
    (hRows :
      let row := fun (B : ℝ) (u : Fin 4 → X × H) (c : Fin 4 → Fin 4 → H) =>
        (∀ i, u i ∈ S ∧ ‖(u i).1‖ ≤ 1) ∧
        (∀ i j, c i j ∈ Z ∧ ‖c i j‖ ≤ B) ∧
        ∀ i, (u i).2 = ∑ j, M (u j) (c i j)
      ∀ B : ℝ, 0 ≤ B →
        ∀ (x : ℕ → Fin 4 → X × H) (c : ℕ → Fin 4 → Fin 4 → H),
          (∀ n, row B (x n) (c n)) →
          ∃ (φ : ℕ → ℕ) (v : Fin 4 → X), StrictMono φ ∧
            Tendsto (fun n i => (x (φ n) i).1) atTop (𝓝 v) ∧
            ∀ (ψ : ℕ → ℕ) (d : Fin 4 → Fin 4 → H), StrictMono ψ →
              Tendsto (fun n => c (φ (ψ n))) atTop (𝓝 d) →
              ∃ w : Fin 4 → X × H, Tendsto (fun n => x (φ (ψ n))) atTop (𝓝 w) ∧
                (∀ i, (w i).1 = v i) ∧ row B w d)
    {D : U × U →L[ℝ] (Fin 4 → Fin 4 → H)}
    {F : U → V} {Rot : (Fin 4 → X) × V → V} {A : Set U} {δ : ℝ}
    (hF : Continuous F) (hRot : Continuous Rot)
    (hA : ∀ b ∈ A, ‖b‖ ≤ δ)
    (hRecover : ∀ (b : ℕ → U) (y : V), (∀ n, b n ∈ A) →
      Tendsto (fun n => F (b n)) atTop (𝓝 y) →
      ∃ z ∈ A, Tendsto b atTop (𝓝 z) ∧ F z = y)
    {ℛ : Set (U × U × (Fin 4 → X × H))} (hClosed : IsClosed ℛ)
    (hRelation : ∀ a b x, (a,b,x) ∈ ℛ → b ∈ A ∧
      F b = Rot ((fun i => (x i).1), F a) ∧
      (∀ i, x i ∈ S ∧ ‖(x i).1‖ ≤ 1) ∧
      (∀ i j, D (a,b) i j ∈ Z) ∧
      (∀ i, (x i).2 = ∑ j, M (x j) (D (a,b) i j)))
    {a b : ℕ → U} {x : ℕ → Fin 4 → X × H} {l : U}
    (hmem : ∀ n, (a n,b n,x n) ∈ ℛ) (ha : Tendsto a atTop (𝓝 l)) :
    ∃ (φ : ℕ → ℕ) (z : U) (w : Fin 4 → X × H), StrictMono φ ∧
      Tendsto (b ∘ φ) atTop (𝓝 z) ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧ (l,z,w) ∈ ℛ := by
  have h n := hRelation _ _ _ (hmem n)
  have hb (n : ℕ) : b n ∈ A := (h n).1
  obtain ⟨B, hB, hBound⟩ := coefficientBound D a b ha (fun n => hA (b n) (hb n))
  obtain ⟨φ, v, hφ, hv, hGraph⟩ := hRows B hB x (fun n => D (a n, b n))
    (fun n => ⟨(h n).2.2.1, fun i j => ⟨(h n).2.2.2.1 i j, hBound n i j⟩,
      (h n).2.2.2.2⟩)
  obtain ⟨z, hz⟩ := recoverOutput hF hRot hRecover ha hb (fun n => (h n).2.1) hφ hv
  have haφ : Tendsto (a ∘ φ) atTop (𝓝 l) := ha.comp hφ.tendsto_atTop
  have hCoeff : Tendsto (fun n => D (a (φ n), b (φ n))) atTop (𝓝 (D (l,z))) :=
    D.continuous.continuousAt.tendsto.comp (haφ.prodMk_nhds hz)
  obtain ⟨w, hw, _, _⟩ := hGraph id (D (l,z)) strictMono_id hCoeff
  refine ⟨φ, z, w, hφ, hz, hw, ?_⟩
  exact hClosed.mem_of_tendsto (haφ.prodMk_nhds (hz.prodMk_nhds hw))
    (Eventually.of_forall fun n => hmem (φ n))

private theorem closedInputProjection {U G : Type u} [MetricSpace U]
    [TopologicalSpace G] {ℛ : Set (U × U × G)}
    (hLift : ∀ (a b : ℕ → U) (x : ℕ → G) (l : U),
      (∀ n, (a n,b n,x n) ∈ ℛ) → Tendsto a atTop (𝓝 l) →
      ∃ (φ : ℕ → ℕ) (z : U) (w : G), StrictMono φ ∧
        Tendsto (b ∘ φ) atTop (𝓝 z) ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧ (l,z,w) ∈ ℛ) :
    IsClosed (Prod.fst '' ℛ) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a l ha hlim
  have hWitness (n : ℕ) : ∃ (b : U) (x : G), (a n,b,x) ∈ ℛ := by
    obtain ⟨⟨_, b, x⟩, hp, rfl⟩ := ha n
    exact ⟨b, x, hp⟩
  choose b x hmem using hWitness
  obtain ⟨_, z, w, _, _, _, hz⟩ := hLift a b x l hmem hlim
  exact ⟨(l,z,w), hz, rfl⟩

private theorem compactFamilyOfLifts {U G : Type u} [MetricSpace U] [MetricSpace G]
    {ℛ : Set (U × U × G)}
    (hLift : ∀ (a b : ℕ → U) (x : ℕ → G) (l : U),
      (∀ n, (a n,b n,x n) ∈ ℛ) → Tendsto a atTop (𝓝 l) →
      ∃ (φ : ℕ → ℕ) (z : U) (w : G), StrictMono φ ∧
        Tendsto (b ∘ φ) atTop (𝓝 z) ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧ (l,z,w) ∈ ℛ)
    {K : Set U} (hK : IsCompact K) : IsCompact (ℛ ∩ Prod.fst ⁻¹' K) := by
  apply IsSeqCompact.isCompact
  intro q hq
  obtain ⟨l, hl, sel, hsel, hLim⟩ :=
    hK.isSeqCompact (x := fun n => (q n).1) (fun n => (hq n).2)
  obtain ⟨φ, z, w, hφ, hz, hw, hmem⟩ :=
    hLift (fun n => (q (sel n)).1) (fun n => (q (sel n)).2.1) (fun n => (q (sel n)).2.2)
      l (fun n => (hq (sel n)).1) hLim
  refine ⟨(l,z,w), ⟨hmem, hl⟩, sel ∘ φ, hsel.comp hφ, ?_⟩
  exact (hLim.comp hφ.tendsto_atTop).prodMk_nhds (hz.prodMk_nhds hw)

theorem common_uniform_gauge_compactness_and_strong_curvature_recovery_make_the_bounded_relation_proper :
  ∀ (X H V₀ : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀],
    ∀ (S₀ : Set (X × H)) (Z₀ : Set H) (M : X × H →L[ℝ] H →L[ℝ] H),
    (let row := fun (B₀ : ℝ) (u : Fin 4 → X × H) (a : Fin 4 → Fin 4 → H) =>
        (∀ i, u i ∈ S₀ ∧ ‖(u i).1‖ ≤ 1) ∧ (∀ i j, a i j ∈ Z₀ ∧ ‖a i j‖ ≤ B₀) ∧
        ∀ i, (u i).2 = ∑ j, M (u j) (a i j)
      ∀ B₀ : ℝ, 0 ≤ B₀ →
      ∀ (u : ℕ → Fin 4 → X × H) (a : ℕ → Fin 4 → Fin 4 → H),
        (∀ n, row B₀ (u n) (a n)) →
        ∃ (φ : ℕ → ℕ) (v : Fin 4 → X), StrictMono φ ∧
          Tendsto (fun n i => (u (φ n) i).1) atTop (𝓝 v) ∧
          ∀ (ψ : ℕ → ℕ) (b : Fin 4 → Fin 4 → H), StrictMono ψ →
            Tendsto (fun n => a (φ (ψ n))) atTop (𝓝 b) →
            ∃ w : Fin 4 → X × H, Tendsto (fun n => u (φ (ψ n))) atTop (𝓝 w) ∧
              (∀ i, (w i).1 = v i) ∧ row B₀ w b) →
      let U := Fin 3 → H
      let Y₀ := X × H
      let G₀ := Fin 4 → Y₀
      ∀ D : U × U →L[ℝ] (Fin 4 → Fin 4 → H),
      ∀ (F : U → V₀) (Rot : (Fin 4 → X) × V₀ → V₀) (A₀ : Set U) (δ : ℝ),
        Continuous F → Continuous Rot → (∀ b ∈ A₀, ‖b‖ ≤ δ) →
        (∀ (b : ℕ → U) (y : V₀), (∀ n, b n ∈ A₀) → Tendsto (fun n => F (b n)) atTop (𝓝 y) →
          ∃ z ∈ A₀, Tendsto b atTop (𝓝 z) ∧ F z = y) →
        ∀ ℛ : Set (U × U × G₀), IsClosed ℛ →
        (∀ a b x, (a,b,x) ∈ ℛ → b ∈ A₀ ∧
          F b = Rot ((fun i => (x i).1), F a) ∧
          (∀ i, x i ∈ S₀ ∧ ‖(x i).1‖ ≤ 1) ∧
          (∀ i j, D (a,b) i j ∈ Z₀) ∧
          (∀ i, (x i).2 = ∑ j, M (x j) (D (a,b) i j))) →
        (∀ (a b : ℕ → U) (x : ℕ → G₀) (l : U), (∀ n, (a n,b n,x n) ∈ ℛ) →
          Tendsto a atTop (𝓝 l) →
          ∃ (φ : ℕ → ℕ) (z : U) (w : G₀), StrictMono φ ∧
            Tendsto (b ∘ φ) atTop (𝓝 z) ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧ (l,z,w) ∈ ℛ) ∧
        IsClosed (Prod.fst '' ℛ) ∧
        ∀ K₀ : Set U, IsCompact K₀ → IsCompact (ℛ ∩ Prod.fst ⁻¹' K₀) := by
  intro X H V₀ _ _ _ _ _ _ S₀ Z₀ M hRows U Y₀ G₀ D F Rot A₀ δ hF hRot hA hRecover
    ℛ hClosed hRelation
  have hLift := fun a b x l hmem ha =>
    recoverLift hRows hF hRot hA hRecover hClosed hRelation
      (a := a) (b := b) (x := x) (l := l) hmem ha
  exact ⟨hLift, closedInputProjection hLift, fun _ hK => compactFamilyOfLifts hLift hK⟩

end KnotHolonomy.ProofExecution20261113.TheBoundedClosedGaugeRelationIsProperByUniformAndThenStrongRecovery
