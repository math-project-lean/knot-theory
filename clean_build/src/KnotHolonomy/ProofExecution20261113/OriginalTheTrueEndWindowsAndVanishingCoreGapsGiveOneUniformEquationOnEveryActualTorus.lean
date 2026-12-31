import KnotHolonomy.ProofExecution20261113.OriginalEachActualEndTorusHasSimultaneousUniformVelocitiesInTheLiftAndTheOrdinaryChart
import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualLiftVelocitiesActByTheDifferentiatedPhysicalFrameTransport
import KnotHolonomy.ProofExecution20261113.OriginalUniformErrorsInTheNormalizedColumnsGiveTheActualEndGaugeEquationWithCauchyCoefficients

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput EndRestrictionRelation)

open KnotHolonomy.FullContracts20261013.FloerPerturbations
open private endSlice end_slice_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
set_option synthInstance.maxHeartbeats 1200000
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalEachActualEndTorusHasSimultaneousUniformVelocitiesInTheLiftAndTheOrdinaryChart
open OriginalTheSameActualLiftVelocitiesActByTheDifferentiatedPhysicalFrameTransport
open OriginalUniformErrorsInTheNormalizedColumnsGiveTheActualEndGaugeEquationWithCauchyCoefficients
set_option maxHeartbeats 116000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueEndWindowsAndVanishingCoreGapsGiveOneUniformEquationOnEveryActualTorus

universe u

/-- The signed chart cost need only have an upper bound. Multiplication
by the nonnegative core gap preserves that inequality, also when D = 0. -/
private theorem uniform_core_gap
    {Y : Type*} (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hlim : Tendsto δ atTop (𝓝 0))
    (d : Y → ℝ) (D : ℝ) (hd : ∀ y, d y ≤ D)
    (err : ℕ → Y → ℝ) (herr : ∀ n y, err n y ≤ d y * δ n) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y, err n y < ε := by
  have hsmall : Tendsto (fun n => D * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul D
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall.eventually (gt_mem_nhds hε))
  refine ⟨N, ?_⟩
  intro n hn y
  calc
    err n y ≤ d y * δ n := herr n y
    _ ≤ D * δ n := mul_le_mul_of_nonneg_right (hd y) (hδ n)
    _ < ε := hN n hn


theorem the_two_velocity_bounds_and_the_actual_unitary_changes_give_one_end_equation_on_the_whole_torus :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (r : Completion.PositiveTime) (ht : 1 < r.val)
    (g : IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) side)),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let q := endSlice S.completion side r
    let I₀ := Icc (0 : ℝ) 1
    let Δ := {z : ℂ | ‖z‖ ≤ 1}
    let Y := ULift.{u} (Fin g.arity × ↥Δ × ↥I₀)
    let τ := fun y : Y => y.down.2.2.val
    let β := fun y : Y => g.tori.curve y.down.1 y.down.2.1.val
    let γ := fun y : Y => q ∘ β y
    let p := fun y : Y => γ y (τ y)
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let e := S4StereographicMetric.basis
    ∀ (W : Type u) [Finite W] (O : W → Set E4)
      (Q : W → ℕ → E4 → Matrix2)
      (A B : W → ℕ → Fin 4 → E4 → V) (C₀ : W → Fin 4 → E4 → V)
      (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (F : ℕ → E.NativeConnection) (R : ∀ n, EndRestrictionOutput S (F n))
      (f : ℕ → ∀ p : P S, E.Fiber p ≃L[ℂ] E.Fiber p) (δ : ℕ → ℝ),
      (∀ w, IsOpen (O w)) →
      (∀ w n, ContDiffOn ℝ 1 (Q w n) (O w)) →
      (∀ w n k z, z ∈ O w →
        fderiv ℝ (Q w n) z (e k) + matrixRead (B w n k z) * Q w n z =
          Q w n z * matrixRead (A w n k z)) →
      (∀ w k, TendstoUniformlyOn (fun n => B w n k) (C₀ w k) atTop (O w)) →
      (∀ n, (A₁ n).val.val = F n) → (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ (J : Type u) (ρ : J → W) (U : J → Set (P S))
        (H L : J → P S → E4) (a : J → P S) (χ : J → P S → ℝ) (C : J → ℝ),
        let K := fun j => restrictedFrame E (a j)
        let m := fun j n y (v : E4) => ∑ k : Fin 4,
          v k • matrixRead (A (ρ j) n k (H j (p y)))
        (∀ j, IsOpen (U j)) →
        (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (H j) (U j)) →
        (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (L j) (U j)) →
        (∀ y, ∃ j, p y ∈ U j) →
        (∀ j, MapsTo (H j) (U j) (O (ρ j))) →
        (∀ j k, ASDConfiguration.SmoothSection E (cutColumn E (a j) (χ j) k)) →
        (∀ j z, z ∈ U j → χ j =ᶠ[𝓝 z] (fun _ => 1)) →
        (∀ j y, p y ∈ U j → ∀ v w : E4,
          HasDerivAt (fun s => H j (γ y s)) v (τ y) →
          HasDerivAt (fun s => L j (γ y s)) w (τ y) →
          ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2) (r₀ : Matrix2),
            HasDerivAt T dT (τ y) ∧
            (∀ M, dT M = T (τ y) M * r₀ - r₀ * T (τ y) M) ∧
            (∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
              ∀ M, T (τ y) M = D * M * star D) ∧
            (∀ n, ∀ᶠ s in 𝓝 (τ y), ∀ z,
              op (T s (Q (ρ j) n (H j (γ y s)))) (K j (γ y s) z) =
                K j (γ y s) (f n (γ y s) z)) ∧
            ∀ n, ‖cutColumnMatrix E (a j) (χ j) (A₁ n) (p y)
              (realCurveTangent (𝓡 4) (γ y) (τ y)) - (T (τ y) (m j n y v) + r₀)‖ ≤
                C j * (∑ k : Fin 4, ‖w k‖) * δ n) →
        ∀ G : ℕ → Z → SU2,
          (∀ n x z, op (G n x : Matrix2) (ASDReference.endCoefficient E side (q x) z) =
            ASDReference.endCoefficient E side (q x) (f n (q x) z)) →
          ∃ H₁ : ℕ → Y → Matrix2,
            (∀ n y, HasDerivWithinAt (fun s => (G n (β y s) : Matrix2))
              ((G n (β y (τ y)) : Matrix2) *
                ((R n).connection side r ht).val (β y (τ y)) (realCurveTangent (𝓡 3) (β y) (τ y)) -
                  H₁ n y * (G n (β y (τ y)) : Matrix2)) I₀ (τ y)) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y, ‖H₁ m y - H₁ n y‖ < ε) := by
  intro Knot disk ν omega S side r ht g
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro Z q I₀ Δ Y τ β γ p E op e W instW O Q A B C₀ A₁ F R f δ
    hO hQ heq hB hF hδ hlim J ρ U H L a χ C K m
    hU hH hL hcover hmap hs hχ hframes G hG
  -- Use the actual torus once. The ordinary-chart velocity is kept
  -- with the same patch as the lifted velocity used for transport.
  obtain ⟨hβ, _, _, hpatches⟩ :=
    the_same_compact_family_of_end_curves_has_one_choice_of_patches_and_two_uniformly_bounded_velocities
      S side r g
  obtain ⟨σ, v, w, D, hD, hmem, hv, hw, hvD, hwD⟩ :=
    hpatches J U H L C hU hH hL hcover
  have hselected := fun y : Y =>
    hframes (σ y) y (hmem y) (v y) (w y) (hv y) (hw y)
  choose T dT r₀ hT hdT hunit hread herror using hselected
  let ι := fun y => ρ (σ y)
  let z := fun (y : Y) (s : ℝ) => H (σ y) (γ y s)
  have hz : ∀ y, z y (τ y) ∈ O (ι y) :=
    fun y => hmap (σ y) (hmem y)
  have hz' : ∀ y, HasDerivWithinAt (z y) (v y) I₀ (τ y) :=
    fun y => (hv y).hasDerivWithinAt
  have hT' : ∀ y, HasDerivWithinAt (T y) (dT y) I₀ (τ y) :=
    fun y => (hT y).hasDerivWithinAt
  -- Both matrix coefficients use the same additive correction r₀.
  let Q' := fun (n : ℕ) (y : Y) (s : ℝ) => T y s (Q (ι y) n (z y s))
  let A' := fun n y => T y (τ y) (m (σ y) n y (v y)) + r₀ y
  let B' := fun (n : ℕ) (y : Y) =>
    T y (τ y) (∑ k : Fin 4, v y k • matrixRead (B (ι y) n k (z y (τ y)))) + r₀ y
  have htransport :
      (∀ n y, HasDerivWithinAt (Q' n y)
        (Q' n y (τ y) * A' n y - B' n y * Q' n y (τ y)) I₀ (τ y)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
        ‖B' m y - B' n y‖ < ε) :=
    the_full_transported_chart_coefficients_share_the_corrected_equation_and_the_uniform_cauchy_bound
      W Y O Q A B C₀ hO hQ heq hB ι τ z v hz hz' ⟨D, hD, hvD⟩
      T dT r₀ hT' hdT hunit
  let cost := fun y => C (σ y) * (∑ k : Fin 4, ‖w y k‖)
  let err := fun n y =>
    ‖cutColumnMatrix E (a (σ y)) (χ (σ y)) (A₁ n) (p y)
      (realCurveTangent (𝓡 4) (γ y) (τ y)) - A' n y‖
  have herr : ∀ n y, err n y ≤ cost y * δ n :=
    fun n y => herror y n
  have hgap := uniform_core_gap δ hδ hlim cost D hwD err herr
  have hτ : ∀ y, τ y ∈ I₀ := fun y => y.down.2.2.property
  have hcut : ∀ y k, ASDConfiguration.SmoothSection E
      (cutColumn E (a (σ y)) (χ (σ y)) k) :=
    fun y k => hs (σ y) k
  have hone : ∀ y, χ (σ y) =ᶠ[𝓝 (p y)] (fun _ => 1) :=
    fun y => hχ (σ y) (p y) (hmem y)
  have hQ' : ∀ n y, ∀ᶠ s in 𝓝 (τ y), ∀ z₀,
      op (Q' n y s) (K (σ y) (γ y s) z₀) =
        K (σ y) (γ y s) (f n (γ y s) z₀) :=
    fun n y => hread y n
  exact the_same_uniformly_approximated_columns_control_the_original_spatial_connection_in_the_end_frame
    S side r ht Y τ β (a ∘ σ) (χ ∘ σ) A₁ F R f G Q' A' B'
    hτ hβ hcut hone hF hG hQ' htransport.1 htransport.2 hgap


end KnotHolonomy.ProofExecution20261113.OriginalTheTrueEndWindowsAndVanishingCoreGapsGiveOneUniformEquationOnEveryActualTorus
