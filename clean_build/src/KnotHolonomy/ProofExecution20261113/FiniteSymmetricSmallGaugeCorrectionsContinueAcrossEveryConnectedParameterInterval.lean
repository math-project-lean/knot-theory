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

namespace KnotHolonomy.ProofExecution20261113.FiniteSymmetricSmallGaugeCorrectionsContinueAcrossEveryConnectedParameterInterval

universe u

private theorem eventualSymmetryAlong
    {E Γ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (T : E → E → E) (U : Γ → E →L[ℝ] E)
    (D₀ : Set E) (B : ℝ → E) (t : ℝ)
    (hB : ∀ s, B s ∈ D₀)
    (hSym : ∀ᶠ v in 𝓝 (0 : E), ∀ a ∈ D₀, ∀ γ,
      P (T a v) = 0 → P v = v →
        P (T a (U γ v)) = 0 ∧ P (U γ v) = U γ v) :
    ∀ᶠ p in 𝓝 (t, (0 : E)), ∀ γ,
      P (T (B p.1) p.2) = 0 → P p.2 = p.2 →
        P (T (B p.1) (U γ p.2)) = 0 ∧ P (U γ p.2) = U γ p.2 := by
  have hSnd : Tendsto (Prod.snd : ℝ × E → E) (𝓝 (t, (0 : E))) (𝓝 (0 : E)) :=
    continuous_snd.continuousAt
  filter_upwards [hSnd.eventually hSym] with p hp
  exact hp (B p.1) (hB p.1)

private theorem eventualGaugeMembership
    {E G Γ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (g : E → G) (U : Γ → E →L[ℝ] E) (G₀ : Set G)
    (ξ : ℝ → E) (t : ℝ) (hξ0 : ξ t = 0) (hξc : ContinuousAt ξ t)
    (hG : ∀ᶠ v in 𝓝 (0 : E), P v = v → (∀ γ, U γ v = v) → g v ∈ G₀)
    (hFixed : ∀ᶠ s in 𝓝 t, P (ξ s) = ξ s ∧ ∀ γ, U γ (ξ s) = ξ s) :
    ∀ᶠ s in 𝓝 t, g (ξ s) ∈ G₀ := by
  have hξ : Tendsto ξ (𝓝 t) (𝓝 (0 : E)) := by
    rw [← hξ0]
    exact hξc.tendsto
  filter_upwards [hξ.eventually hG, hFixed] with s hs hf
  exact hs hf.1 hf.2

private theorem composeSmallCorrection
    {E G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (g : E → G) (act : G → E → E)
    (D₀ : Set E) (G₀ : Set G) (δ : ℝ)
    (hComp : ∀ x ∈ G₀, ∀ y ∈ G₀, ∃ z ∈ G₀, ∀ a ∈ D₀, act z a = act x (act y a))
    (a : E) (x : G) (v : E)
    (ha : a ∈ D₀) (hx : x ∈ G₀) (hv : g v ∈ G₀)
    (hProjection : P (act (g v) (act x a)) = 0)
    (hNorm : ‖act (g v) (act x a)‖ < δ) :
    ∃ z, (z ∈ G₀ ∧ P (act z a) = 0 ∧ ‖act z a‖ ≤ δ) ∧
      act z a = act (g v) (act x a) := by
  obtain ⟨z, hz, hza⟩ := hComp (g v) hv x hx
  have hEq := hza a ha
  refine ⟨z, ⟨hz, ?_, ?_⟩, hEq⟩
  · rw [hEq]
    exact hProjection
  · rw [hEq]
    exact hNorm.le

private theorem closedSolutionParameters
    {E G : Type u} [TopologicalSpace E]
    (D₀ : Set E) (A : ℝ → E) (sol : E → G → Prop)
    (hA : Continuous A) (hAD : ∀ t, A t ∈ D₀)
    (hProjection : IsClosed {a | a ∈ D₀ ∧ ∃ x, sol a x}) :
    IsClosed {t | ∃ x, sol (A t) x} := by
  have hPreimage :
      A ⁻¹' {a | a ∈ D₀ ∧ ∃ x, sol a x} = {t | ∃ x, sol (A t) x} := by
    ext t
    exact ⟨fun ht => ht.2, fun ht => ⟨hAD t, ht⟩⟩
  rw [← hPreimage]
  exact hProjection.preimage hA

private theorem preconnectedSubsetOfLocallyOpenClosed
    (I₀ K : Set ℝ) (hI : IsPreconnected I₀) (hK : IsClosed K)
    (hLocal : ∀ t ∈ I₀, t ∈ K → K ∈ 𝓝 t)
    (hSeed : (I₀ ∩ K).Nonempty) : I₀ ⊆ K := by
  -- The interior of the closed parameter set and its complement cover the interval.
  have hCover : I₀ ⊆ interior K ∪ Kᶜ := by
    intro t ht
    by_cases htK : t ∈ K
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (hLocal t ht htK))
    · exact Or.inr htK
  have hDisjoint : Disjoint (interior K) Kᶜ := by
    refine Set.disjoint_left.mpr ?_
    intro t ht htCompl
    exact htCompl (interior_subset ht)
  obtain ⟨t, htI, htK⟩ := hSeed
  have hNonempty : (I₀ ∩ interior K).Nonempty :=
    ⟨t, htI, mem_interior_iff_mem_nhds.mpr (hLocal t htI htK)⟩
  exact (IsPreconnected.subset_left_of_subset_union isOpen_interior hK.isOpen_compl
    hDisjoint hCover hNonempty hI).trans interior_subset


theorem the_closed_small_solution_projection_extends_by_the_same_equivariant_correction_on_the_whole_interval :
  ∀ (E G : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G],
    ∀ (P : E →L[ℝ] E) (g : E → G) (act : G → E → E),
      (∀ x, Continuous (act x)) →
      let T := fun (a v : E) => act (g v) a
      ∀ δ : ℝ, 0 < δ →
      (
        ∀ (A : ℝ → E) (t : ℝ), ContinuousAt A t → P (A t) = 0 → ‖A t‖ < δ →
        ∀ (Γ : Type u) [Fintype Γ] (U : Γ → E →L[ℝ] E),
          (∀ᶠ p in 𝓝 (t, (0 : E)), ∀ γ,
            P (T (A p.1) p.2) = 0 → P p.2 = p.2 →
              P (T (A p.1) (U γ p.2)) = 0 ∧ P (U γ p.2) = U γ p.2) →
          ∃ ξ : ℝ → E, ξ t = 0 ∧ ContinuousAt ξ t ∧
            (∀ᶠ s in 𝓝 t, P (T (A s) (ξ s)) = 0 ∧ P (ξ s) = ξ s ∧
              ‖T (A s) (ξ s)‖ < δ ∧ (∀ γ, U γ (ξ s) = ξ s) ∧
              ‖ξ s‖ ≤ (2 * ‖P‖ + 1) * ‖A s - A t‖) ∧
            ∀ᶠ p in 𝓝 (t, (0 : E)),
              (P (T (A p.1) p.2) = 0 ∧ P p.2 = p.2) ↔ ξ p.1 = p.2) →
        ∀ (Γ : Type u) [Fintype Γ] (U : Γ → E →L[ℝ] E) (D₀ : Set E) (G₀ : Set G),
          (∀ x ∈ G₀, ∀ a ∈ D₀, act x a ∈ D₀) →
          (∀ x ∈ G₀, ∀ y ∈ G₀, ∃ z ∈ G₀, ∀ a ∈ D₀, act z a = act x (act y a)) →
          (∀ᶠ v in 𝓝 (0 : E), P v = v → (∀ γ, U γ v = v) → g v ∈ G₀) →
          (∀ᶠ v in 𝓝 (0 : E), ∀ a ∈ D₀, ∀ γ,
            P (T a v) = 0 → P v = v → P (T a (U γ v)) = 0 ∧ P (U γ v) = U γ v) →
          let sol := fun (a : E) x => x ∈ G₀ ∧ P (act x a) = 0 ∧ ‖act x a‖ ≤ δ
          IsClosed {a | a ∈ D₀ ∧ ∃ x, sol a x} →
          ∀ (I₀ : Set ℝ) (A : ℝ → E) (h : ℝ → ℝ), IsPreconnected I₀ → Continuous A →
            (∀ t, A t ∈ D₀) →
            (∀ t ∈ I₀, ∀ x, sol (A t) x → ‖act x (A t)‖ ≤ h t ∧ h t < δ) →
            (∃ t ∈ I₀, ∃ x, sol (A t) x) →
            (∀ t ∈ I₀, ∃ x, sol (A t) x ∧ ‖act x (A t)‖ ≤ h t ∧ ‖act x (A t)‖ < δ) ∧
            ∀ t ∈ I₀, ∀ x, sol (A t) x →
              ∃ ξ : ℝ → E, ξ t = 0 ∧ ContinuousAt ξ t ∧
                ∀ᶠ s in 𝓝 t, g (ξ s) ∈ G₀ ∧ (∀ γ, U γ (ξ s) = ξ s) ∧
                  P (T (act x (A s)) (ξ s)) = 0 ∧ ‖T (act x (A s)) (ξ s)‖ < δ ∧
                  ‖ξ s‖ ≤ (2 * ‖P‖ + 1) * ‖act x (A s) - act x (A t)‖ ∧
                  ∃ z, sol (A s) z ∧ act z (A s) = T (act x (A s)) (ξ s) := by
  intro E G _ _ _ _ P g act hAct T δ _hδ hLocal Γ _ U D₀ G₀
    hD hComp hG hSym sol hClosed I₀ A h hI hA hAD hBound hSeed
  -- Work at each given solution, keeping its gauge fixed along the input path.
  have hCorrect :
      ∀ t ∈ I₀, ∀ x, sol (A t) x →
        ∃ ξ : ℝ → E, ξ t = 0 ∧ ContinuousAt ξ t ∧
          ∀ᶠ s in 𝓝 t, g (ξ s) ∈ G₀ ∧ (∀ γ, U γ (ξ s) = ξ s) ∧
            P (T (act x (A s)) (ξ s)) = 0 ∧ ‖T (act x (A s)) (ξ s)‖ < δ ∧
            ‖ξ s‖ ≤ (2 * ‖P‖ + 1) * ‖act x (A s) - act x (A t)‖ ∧
            ∃ z, sol (A s) z ∧ act z (A s) = T (act x (A s)) (ξ s) := by
    intro t ht x hx
    let B : ℝ → E := fun s => act x (A s)
    have hB : ∀ s, B s ∈ D₀ := fun s => hD x hx.1 (A s) (hAD s)
    have hBc : Continuous B := (hAct x).comp hA
    have hBt : P (B t) = 0 := hx.2.1
    have hBsmall : ‖B t‖ < δ :=
      lt_of_le_of_lt (hBound t ht x hx).1 (hBound t ht x hx).2
    have hBSym := eventualSymmetryAlong P T U D₀ B t hB hSym
    obtain ⟨ξ, hξ0, hξc, hBranch, _⟩ :=
      hLocal B t hBc.continuousAt hBt hBsmall Γ U hBSym
    have hFixed : ∀ᶠ s in 𝓝 t, P (ξ s) = ξ s ∧ ∀ γ, U γ (ξ s) = ξ s := by
      filter_upwards [hBranch] with s hs
      exact ⟨hs.2.1, hs.2.2.2.1⟩
    have hGauge := eventualGaugeMembership P g U G₀ ξ t hξ0 hξc hG hFixed
    refine ⟨ξ, hξ0, hξc, ?_⟩
    filter_upwards [hGauge, hBranch] with s hsG hs
    obtain ⟨hsP, _, hsSmall, hsSym, hsEstimate⟩ := hs
    refine ⟨hsG, hsSym, hsP, hsSmall, hsEstimate, ?_⟩
    exact composeSmallCorrection P g act D₀ G₀ δ hComp (A s) x (ξ s)
      (hAD s) hx.1 hsG hsP hsSmall
  let K : Set ℝ := {t | ∃ x, sol (A t) x}
  have hK : IsClosed K := closedSolutionParameters D₀ A sol hA hAD hClosed
  have hKLocal : ∀ t ∈ I₀, t ∈ K → K ∈ 𝓝 t := by
    intro t ht htK
    obtain ⟨x, hx⟩ := htK
    obtain ⟨ξ, _, _, hBranch⟩ := hCorrect t ht x hx
    change ∀ᶠ s in 𝓝 t, s ∈ K
    filter_upwards [hBranch] with s hs
    obtain ⟨z, hz, _⟩ := hs.2.2.2.2.2
    exact ⟨z, hz⟩
  have hNonempty : (I₀ ∩ K).Nonempty := by
    obtain ⟨t, ht, x, hx⟩ := hSeed
    exact ⟨t, ht, x, hx⟩
  have hAll := preconnectedSubsetOfLocallyOpenClosed I₀ K hI hK hKLocal hNonempty
  refine ⟨?_, hCorrect⟩
  intro t ht
  obtain ⟨x, hx⟩ := hAll ht
  obtain ⟨hxBound, hStrict⟩ := hBound t ht x hx
  exact ⟨x, hx, hxBound, lt_of_le_of_lt hxBound hStrict⟩

end KnotHolonomy.ProofExecution20261113.FiniteSymmetricSmallGaugeCorrectionsContinueAcrossEveryConnectedParameterInterval
