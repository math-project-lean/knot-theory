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

namespace KnotHolonomy.ProofExecution20261113.TheUniformInteriorAndClosedOrbitEstimatesGiveOneSmallGaugeSelectionForEveryFiniteSymmetry

universe u

private theorem zeroProjectionIff
    {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : H →L[ℝ] H) (b : Fin 3 → H) :
    (fun i => R (b i)) = 0 ↔ ∀ i, R (b i) = 0 := by
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    exact funext h

private theorem sameSolutions
    {H G₀ : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : H →L[ℝ] H) (act : G₀ → (Fin 3 → H) → (Fin 3 → H))
    (G₁ : Set G₀) (δ : ℝ) :
    (fun a x => x ∈ G₁ ∧ (∀ i, R (act x a i) = 0) ∧ ‖act x a‖ ≤ δ) =
    (fun a x => x ∈ G₁ ∧ (fun i => R (act x a i)) = 0 ∧ ‖act x a‖ ≤ δ) := by
  funext a x
  apply propext
  exact and_congr Iff.rfl (and_congr (zeroProjectionIff R (act x a)).symm Iff.rfl)

private theorem kernelOfUnitAction
    {H G₀ : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Z₀ : Set H) (R : H →L[ℝ] H) (unit : G₀ → Prop)
    (act : G₀ → (Fin 3 → H) → (Fin 3 → H))
    (hreg : ∀ x a, unit x → (∀ i, a i ∈ Z₀) → ∀ i, act x a i ∈ Z₀)
    (a : Fin 3 → H) (x : G₀)
    (ha : ∀ i, a i ∈ Z₀) (hx : unit x)
    (hπ : (fun i => R (act x a i)) = 0) :
    act x a ∈ {b : Fin 3 → H | ∀ i, b i ∈ Z₀ ∧ R (b i) = 0} := by
  have hslots := (zeroProjectionIff R (act x a)).mp hπ
  have hregular := hreg x a hx ha
  exact fun i => ⟨hregular i, hslots i⟩

private theorem compactGaugesAlongPath
    {E G : Type u} [TopologicalSpace E] [TopologicalSpace G]
    (D : Set E) (sol : E → G → Prop)
    (hcompact : ∀ B : Set E, IsCompact B →
      IsCompact {p : E × G | p.1 ∈ B ∧ p.1 ∈ D ∧ sol p.1 p.2})
    (a : ℝ → E) (ha : Continuous a) (hD : ∀ t, a t ∈ D) :
    IsCompact {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, sol (a t) x} := by
  let I₀ := Set.Icc (0 : ℝ) 1
  let graph := {p : E × G | p.1 ∈ a '' I₀ ∧ p.1 ∈ D ∧ sol p.1 p.2}
  have hpath : IsCompact (a '' I₀) := isCompact_Icc.image ha
  have hgraph : IsCompact graph := hcompact (a '' I₀) hpath
  have hproject :
      Prod.snd '' graph = {x | ∃ t ∈ I₀, sol (a t) x} := by
    ext x
    constructor
    · rintro ⟨⟨b, y⟩, ⟨⟨t, ht, hb⟩, _, hsol⟩, hy⟩
      change a t = b at hb
      change y = x at hy
      subst b
      subst y
      exact ⟨t, ht, hsol⟩
    · rintro ⟨t, ht, hsol⟩
      exact ⟨(a t, x), ⟨⟨t, ht, rfl⟩, hD t, hsol⟩, rfl⟩
  exact hproject ▸ hgraph.image continuous_snd

private theorem interiorAlongPath
    {E G V : Type u} [NormedAddCommGroup E] [NormedAddCommGroup V]
    (act : G → E → E) (sol : E → G → Prop) (F : E → V)
    (c δ ε : ℝ) (hδ : 0 < δ) (hc : 0 < c) (hmargin : 2 * c * ε < δ / 2)
    (a : ℝ → E) (hsmall : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F (a t)‖ ≤ ε)
    (hsharp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, sol (a t) x →
      ‖act x (a t)‖ ≤ 2 * c * ‖F (a t)‖) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, sol (a t) x →
      ‖act x (a t)‖ ≤ 2 * c * ‖F (a t)‖ ∧ 2 * c * ‖F (a t)‖ < δ := by
  intro t ht x hx
  have hfactor : 0 ≤ 2 * c := mul_nonneg zero_le_two hc.le
  have hle := mul_le_mul_of_nonneg_left (hsmall t ht) hfactor
  exact ⟨hsharp t ht x hx, lt_of_le_of_lt hle (hmargin.trans (half_lt_self hδ))⟩

theorem the_closed_radius_and_bilateral_local_inverse_choose_the_same_uniform_path_of_small_orbits :
  ∀ (H G₀ V₀ : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G₀] [NormedAddCommGroup V₀],
    let V₃ := Fin 3 → H
    ∀ (Z₀ : Set H) (R : H →L[ℝ] H) (unit : G₀ → Prop) (g : V₃ → G₀)
      (act : G₀ → V₃ → V₃) (F : V₃ → V₀) (c : ℝ), 0 < c →
      let π₀ := fun (a : V₃) (i : Fin 3) => R (a i)
      let reg := fun (a : V₃) => ∀ i, a i ∈ Z₀
      let Ker := {x : V₃ | ∀ i, x i ∈ Z₀ ∧ R (x i) = 0}
      let T := fun (a v : V₃) => act (g v) a
      (∀ x a, unit x → reg a → reg (act x a)) →
      (
      ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ ≤ r →
        ∀ (Γ : Type u) [Fintype Γ] (U : Γ → V₃ →L[ℝ] V₃) (D₀ : Set V₃) (G₁ : Set G₀),
          g 0 ∈ G₁ →
          (∀ x ∈ G₁, ∀ a ∈ D₀, act x a ∈ D₀) →
          (∀ x ∈ G₁, ∀ y ∈ G₁, ∃ z ∈ G₁, ∀ a ∈ D₀, act z a = act x (act y a)) →
          (∀ᶠ v in 𝓝 (0 : V₃), π₀ v = v → (∀ γ, U γ v = v) → g v ∈ G₁) →
          (∀ᶠ v in 𝓝 (0 : V₃), ∀ a ∈ D₀, ∀ γ,
            π₀ (T a v) = 0 → π₀ v = v → π₀ (T a (U γ v)) = 0 ∧ π₀ (U γ v) = U γ v) →
          let sol := fun (a : V₃) x => x ∈ G₁ ∧ π₀ (act x a) = 0 ∧ ‖act x a‖ ≤ δ
          IsClosed {a | a ∈ D₀ ∧ ∃ x, sol a x} →
          ∀ (A : ℝ → V₃) (h : ℝ → ℝ), Continuous A → A 0 = 0 →
            (∀ t, A t ∈ D₀) →
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, sol (A t) x → ‖act x (A t)‖ ≤ h t ∧ h t < δ) →
            ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ x, sol (A t) x ∧
              ‖act x (A t)‖ ≤ h t ∧ ‖act x (A t)‖ < δ) →
      (
        ∀ r : ℝ, 0 < r →
          ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ r ∧ 0 < ε ∧ 2 * c * ε < δ / 2 ∧
            (∀ a x, reg a → unit x → act x a ∈ Ker → ‖act x a‖ ≤ δ →
              ∀ η : ℝ, ‖F a‖ ≤ η → η ≤ ε →
                ‖act x a‖ ≤ 2 * c * η ∧ ‖act x a‖ < δ / 2) ∧
            ∀ (D₀ : Set V₃) (G₁ : Set G₀), IsClosed D₀ → IsClosed G₁ →
              (∀ a ∈ D₀, reg a) → (∀ x ∈ G₁, unit x) →
              let sol := fun (a : V₃) x => x ∈ G₁ ∧
                (∀ i, R (act x a i) = 0) ∧ ‖act x a‖ ≤ δ
              IsClosed {a | a ∈ D₀ ∧ ∃ x, sol a x} ∧
              ∀ B₀ : Set V₃, IsCompact B₀ →
                IsCompact {p : V₃ × G₀ | p.1 ∈ B₀ ∧ p.1 ∈ D₀ ∧ sol p.1 p.2}) →
      ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ 2 * c * ε < δ / 2 ∧
        ∀ (Γ : Type u) [Fintype Γ] (U : Γ → V₃ →L[ℝ] V₃) (D₀ : Set V₃) (G₁ : Set G₀),
          (∀ a ∈ D₀, reg a) → (∀ x ∈ G₁, unit x) →
          (
          IsClosed D₀ ∧ IsClosed G₁ ∧ g 0 ∈ G₁ ∧
          (∀ x ∈ G₁, ∀ a ∈ D₀, act x a ∈ D₀) ∧
          (∀ x ∈ G₁, ∀ y ∈ G₁, ∃ z ∈ G₁, ∀ a ∈ D₀, act z a = act x (act y a)) ∧
          (∀ᶠ v in 𝓝 (0 : V₃), π₀ v = v → (∀ γ, U γ v = v) → g v ∈ G₁) ∧
          (∀ᶠ v in 𝓝 (0 : V₃), ∀ a ∈ D₀, ∀ γ,
            π₀ (act (g v) a) = 0 → π₀ v = v →
              π₀ (act (g (U γ v)) a) = 0 ∧ π₀ (U γ v) = U γ v)) →
          ∀ a : ℝ → V₃, Continuous a → a 0 = 0 → (∀ t, a t ∈ D₀) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F (a t)‖ ≤ ε) →
          let ok := fun t x => x ∈ G₁ ∧ π₀ (act x (a t)) = 0 ∧ ‖act x (a t)‖ ≤ δ
          IsCompact {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ok t x} ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ x, ok t x ∧ act x (a t) ∈ D₀ ∧
            ‖act x (a t)‖ ≤ 2 * c * ‖F (a t)‖ ∧ ‖act x (a t)‖ < δ / 2 := by
  intro H G₀ V₀ _ _ _ _ V₃ Z₀ R unit g act F c hc π₀ reg Ker T hreg hbranch hclosed
  obtain ⟨r, hr, hcontinue⟩ := hbranch
  obtain ⟨δ, ε, hδ, hδr, hε, hmargin, hbound, hproper⟩ := hclosed r hr
  refine ⟨δ, ε, hδ, hε, hmargin, ?_⟩
  intro Γ _ U D₀ G₁ hDreg hGunit hsym
  obtain ⟨hDclosed, hGclosed, hg, hstable, hcompose, hfixed, hequiv⟩ := hsym
  let sol := fun (b : V₃) x => x ∈ G₁ ∧ π₀ (act x b) = 0 ∧ ‖act x b‖ ≤ δ
  have hgraphs := hproper D₀ G₁ hDclosed hGclosed hDreg hGunit
  have hproj :
      IsClosed {b | b ∈ D₀ ∧ ∃ x, sol b x} ∧
      ∀ B : Set V₃, IsCompact B →
        IsCompact {p : V₃ × G₀ | p.1 ∈ B ∧ p.1 ∈ D₀ ∧ sol p.1 p.2} := by
    have heq :
        (fun (b : V₃) x => x ∈ G₁ ∧ (∀ i, R (act x b i) = 0) ∧ ‖act x b‖ ≤ δ) = sol :=
      sameSolutions R act G₁ δ
    rw [← heq]
    exact hgraphs
  intro a ha ha₀ haD hsmall ok
  refine ⟨compactGaugesAlongPath D₀ sol hproj.2 a ha haD, ?_⟩
  have hsharp :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, sol (a t) x →
        ‖act x (a t)‖ ≤ 2 * c * ‖F (a t)‖ ∧ ‖act x (a t)‖ < δ / 2 := by
    intro t ht x hx
    have hregular : reg (a t) := hDreg (a t) (haD t)
    have hunit : unit x := hGunit x hx.1
    have hker : act x (a t) ∈ Ker :=
      kernelOfUnitAction Z₀ R unit act hreg (a t) x hregular hunit hx.2.1
    exact hbound (a t) x hregular hunit hker hx.2.2 ‖F (a t)‖ le_rfl (hsmall t ht)
  let h := fun t => 2 * c * ‖F (a t)‖
  have hinterior :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, sol (a t) x →
        ‖act x (a t)‖ ≤ h t ∧ h t < δ :=
    interiorAlongPath act sol F c δ ε hδ hc hmargin a hsmall
      (fun t ht x hx => (hsharp t ht x hx).1)
  have horbit := hcontinue δ hδ hδr Γ U D₀ G₁ hg hstable hcompose hfixed hequiv
    hproj.1 a h ha ha₀ haD hinterior
  intro t ht
  obtain ⟨x, hx, hle, _⟩ := horbit t ht
  exact ⟨x, hx, hstable x hx.1 (a t) (haD t), hle, (hsharp t ht x hx).2⟩

end KnotHolonomy.ProofExecution20261113.TheUniformInteriorAndClosedOrbitEstimatesGiveOneSmallGaugeSelectionForEveryFiniteSymmetry
