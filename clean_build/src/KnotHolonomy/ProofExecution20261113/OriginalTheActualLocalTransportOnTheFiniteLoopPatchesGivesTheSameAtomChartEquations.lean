import KnotHolonomy.ProofExecution20261113.OriginalEveryActualAtomHasFinitelyManyBufferedLocalLiftsAndUniformlyBoundedVelocities
import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualLiftVelocitiesActByTheDifferentiatedPhysicalFrameTransport
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalChartEquationsOnTheLoopsGiveTheFullCutColumnIntertwining

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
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
open scoped Classical
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open OriginalEveryActualAtomHasFinitelyManyBufferedLocalLiftsAndUniformlyBoundedVelocities OriginalTheSameActualLiftVelocitiesActByTheDifferentiatedPhysicalFrameTransport OriginalTheSamePhysicalChartEquationsOnTheLoopsGiveTheFullCutColumnIntertwining
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
private abbrev patchMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] patchMatrixOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualLocalTransportOnTheFiniteLoopPatchesGivesTheSameAtomChartEquations

universe u

/-- Lift the parameter index to the chart universe and evaluate at the original points. -/
private theorem transport_on_original_indices :
  ∀ (W : Type u) (Y : Type) [Finite W]
    (X : W → Set (Model 4)) (Q : W → ℕ → Model 4 → Matrix2)
    (A B : W → ℕ → Fin 4 → Model 4 → V) (C : W → Fin 4 → Model 4 → V),
    let e := S4StereographicMetric.basis
    (∀ w, IsOpen (X w)) →
    (∀ w n, ContDiffOn ℝ 1 (Q w n) (X w)) →
    (∀ w n j z, z ∈ X w →
      fderiv ℝ (Q w n) z (e j) + matrixRead (B w n j z) * Q w n z =
        Q w n z * matrixRead (A w n j z)) →
    (∀ w j, TendstoUniformlyOn (fun n => B w n j) (C w j) atTop (X w)) →
    ∀ (σ : Y → W) (τ : Y → ℝ) (z : Y → ℝ → Model 4) (v : Y → Model 4),
    let I₀ := Icc (0 : ℝ) 1
    let a := fun n y => ∑ j : Fin 4, v y j • matrixRead (A (σ y) n j (z y (τ y)))
    let b := fun n y => ∑ j : Fin 4, v y j • matrixRead (B (σ y) n j (z y (τ y)))
    let q := fun n y s => Q (σ y) n (z y s)
    (∀ y, z y (τ y) ∈ X (σ y)) →
    (∀ y, HasDerivAt (z y) (v y) (τ y)) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ y j, ‖v y j‖ ≤ D) →
    ∀ (T : Y → ℝ → Matrix2 →L[ℝ] Matrix2)
      (dT : Y → Matrix2 →L[ℝ] Matrix2) (R : Y → Matrix2),
      (∀ y, HasDerivAt (T y) (dT y) (τ y)) →
      (∀ y M, dT y M = T y (τ y) M * R y - R y * T y (τ y) M) →
      (∀ y, ∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
        ∀ M, T y (τ y) M = D * M * star D) →
      let G := fun n y s => T y s (q n y s)
      let a₁ := fun n y => T y (τ y) (a n y) + R y
      let b₁ := fun n y => T y (τ y) (b n y) + R y
      ∀ P₀ : ℕ → Y → Matrix2, (∀ n y, a₁ n y = P₀ n y) →
      (∀ n y, HasDerivWithinAt (G n y)
        (G n y (τ y) * P₀ n y - b₁ n y * G n y (τ y)) I₀ (τ y)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
        ‖b₁ m y - b₁ n y‖ < ε) := by
  intro W Y instFinite X Q A B C e hX hQ hrow hconv σ τ z v I₀ a b q
    hz hv hb T dT R hT hcomm hunit G a₁ b₁ P₀ hP
  -- Only the index is raised. In particular, no uniform estimate is
  -- pulled back from a smaller time interval or a smaller chart.
  let downY : ULift.{u} Y → Y := ULift.down
  obtain ⟨D, hD, hbound⟩ := hb
  have hbound' : ∃ d : ℝ, 0 ≤ d ∧
      ∀ y : ULift.{u} Y, ∀ j, ‖v (downY y) j‖ ≤ d :=
    ⟨D, hD, fun y => hbound (downY y)⟩
  have hfull :=
    the_full_transported_chart_coefficients_share_the_corrected_equation_and_the_uniform_cauchy_bound
      W (ULift.{u} Y) X Q A B C hX hQ hrow hconv
      (fun y => σ (downY y)) (fun y => τ (downY y))
      (fun y => z (downY y)) (fun y => v (downY y))
      (fun y => hz (downY y))
      (fun y => (hv (downY y)).hasDerivWithinAt)
      hbound'
      (fun y => T (downY y)) (fun y => dT (downY y)) (fun y => R (downY y))
      (fun y => (hT (downY y)).hasDerivWithinAt)
      (fun y => hcomm (downY y)) (fun y => hunit (downY y))
  constructor
  · intro n y
    rw [← hP n y]
    exact hfull.1 n (ULift.up y)
  · intro ε hε
    obtain ⟨N, hN⟩ := hfull.2 ε hε
    exact ⟨N, fun m hm n hn y => hN m hm n hn (ULift.up y)⟩

/-- Measure the transition in the very same physical frame at each
point. This is an equality on all vectors, even away from the loop core. -/
private theorem same_frame_matrix
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (R : E ≃ₗᵢ[ℂ] SU2Model) :
    op.symm ((R.symm.trans R).toContinuousLinearEquiv.toContinuousLinearMap) = 1 := by
  have hid : (R.symm.trans R).toContinuousLinearEquiv.toContinuousLinearMap =
      (1 : SU2Model →L[ℂ] SU2Model) := by
    apply ContinuousLinearMap.ext
    intro ξ
    exact R.apply_symm_apply ξ
  rw [hid, map_one]

/-- Keep both the original approximating columns and the original
threshold. The auxiliary transition contributes no derivative. -/
private theorem constant_transition_estimate
    {Y : Type*} (τ : Y → ℝ) (I₀ : Set ℝ)
    (D : Y → ℝ → Matrix2) (hD : ∀ y s, D y s = 1)
    (L P₀ : ℕ → Y → Matrix2)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y, ‖L n y - P₀ n y‖ < ε) :
    (∀ y, HasDerivWithinAt (D y) 0 I₀ (τ y)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y,
      ‖L n y - (D y (τ y) * P₀ n y - 0) * star (D y (τ y))‖ < ε) := by
  constructor
  · intro y
    have hconst : D y = (fun _ => 1) := funext (hD y)
    rw [hconst]
    exact (hasDerivAt_const (τ y) (1 : Matrix2)).hasDerivWithinAt
  · intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn y
    rw [hD, one_mul, sub_zero, star_one, mul_one]
    exact hN n hn y

theorem assemble_all_lifted_velocity_equations_and_the_same_approximating_cut_columns_on_the_original_atom :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (J : Type u) (U : J → Set (P S)) (H : J → P S → Model 4)
    (W : Type u) [Finite W] (ρ : J → W) (O : W → Set (Model 4))
    (Q : W → ℕ → Model 4 → Matrix2)
    (A B : W → ℕ → Fin 4 → Model 4 → V) (C : W → Fin 4 → Model 4 → V)
    (A₀ : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (f : ℕ → ∀ q : P S, S.bundle.Fiber q ≃L[ℂ] S.bundle.Fiber q),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let I₀ := Icc (0 : ℝ) 1
    let Y := ↥(tsupport X.ζ) × Fin X.arity × ↥I₀
    let τ := fun y : Y => y.2.2.val
    let c := extChartAt (𝓡 4) X.baseChart
    let γ := fun (y : Y) s => X.Q y.2.1 (c y.1.val, s)
    let q := fun y => γ y (τ y)
    let E := S.bundle
    let R := restrictedFrame E X.frameChart
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let e := S4StereographicMetric.basis
    let a := fun j n y (v : Model 4) => ∑ k : Fin 4,
      v k • matrixRead (A (ρ j) n k (H j (q y)))
    (∀ j, IsOpen (U j)) →
    (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (H j) (U j)) →
    (∀ p ∈ originalWholeLoopImage S X, ∃ j, p ∈ U j) →
    (∀ j, MapsTo (H j) (U j) (O (ρ j))) →
    (∀ w, IsOpen (O w)) →
    (∀ w n, ContDiffOn ℝ 1 (Q w n) (O w)) →
    (∀ w n k z, z ∈ O w →
      fderiv ℝ (Q w n) z (e k) + matrixRead (B w n k z) * Q w n z =
        Q w n z * matrixRead (A w n k z)) →
    (∀ w k, TendstoUniformlyOn (fun n => B w n k) (C w k) atTop (O w)) →
    ∀ L P₀ : ℕ → Y → Matrix2,
    (∀ n y, ∀ χ : P S → ℝ,
      (∀ k, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ k)) →
      χ =ᶠ[𝓝 (q y)] (fun _ => 1) →
      cutColumnMatrix E X.frameChart χ (A₀ n) (q y)
        (realCurveTangent (𝓡 4) (γ y) (τ y)) = L n y) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y, ‖L n y - P₀ n y‖ < ε) →
    (∀ j y, q y ∈ U j → ∀ v : Model 4,
      HasDerivAt (fun s => H j (γ y s)) v (τ y) →
      ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2) (r : Matrix2),
        HasDerivAt T dT (τ y) ∧
        (∀ M, dT M = T (τ y) M * r - r * T (τ y) M) ∧
        (∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
          ∀ M, T (τ y) M = D * M * star D) ∧
        (∀ n, ∀ᶠ s in 𝓝 (τ y), ∀ ξ,
          op (T s (Q (ρ j) n (H j (γ y s)))) (R (γ y s) ξ) =
            R (γ y s) (f n (γ y s) ξ)) ∧
        ∀ n, T (τ y) (a j n y v) + r = P₀ n y) →
    SameAtomChartEquations S X A₀ f := by
  intro Knot disk ν omega S X J U H W instFinite ρ O Q A B C A₀ f
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro I₀ Y τ c γ q E R op e a hU hH hcover hmap hO hQ hrow hconv
    L P₀ hcut happ hlocal
  -- Choose one patch and use its lift and velocity in every row.
  obtain ⟨_, I, label, K, σ, v, hK, hσ, _, hv, hb⟩ :=
    one_finite_choice_of_compact_loop_patches_controls_the_same_velocity_in_every_selected_local_reading
      S X J U H hU hH hcover
  let j : Y → J := fun y => label (σ y)
  let w : Y → W := fun y => ρ (j y)
  let z : Y → ℝ → Model 4 := fun y s => H (j y) (γ y s)
  have hu : ∀ y, q y ∈ U (j y) := by
    intro y
    exact (hK (σ y)).2 (hσ y)
  have hz : ∀ y, z y (τ y) ∈ O (w y) := by
    intro y
    exact hmap (j y) (hu y)
  have hvel : ∀ y, HasDerivAt (z y) (v y) (τ y) := hv
  -- The same transport and correction work for every sequence index.
  have hpoint := fun y : Y => hlocal (j y) y (hu y) (v y) (hvel y)
  choose T dT r hT using hpoint
  have hder : ∀ y, HasDerivAt (T y) (dT y) (τ y) :=
    fun y => (hT y).1
  have hcomm : ∀ y M, dT y M = T y (τ y) M * r y - r y * T y (τ y) M :=
    fun y => (hT y).2.1
  have hunit : ∀ y, ∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
      ∀ M, T y (τ y) M = D * M * star D :=
    fun y => (hT y).2.2.1
  let G := fun n y s => T y s (Q (w y) n (z y s))
  let b := fun n y => ∑ k : Fin 4,
    v y k • matrixRead (B (w y) n k (z y (τ y)))
  let b₁ := fun n y => T y (τ y) (b n y) + r y
  have hsource : ∀ n y, T y (τ y) (a (j y) n y (v y)) + r y = P₀ n y :=
    fun n y => (hT y).2.2.2.2 n
  have heq :
      (∀ n y, HasDerivWithinAt (G n y)
        (G n y (τ y) * P₀ n y - b₁ n y * G n y (τ y)) I₀ (τ y)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
        ‖b₁ m y - b₁ n y‖ < ε) :=
    transport_on_original_indices W Y O Q A B C hO hQ hrow hconv
      w τ z v hz hvel hb T dT r hder hcomm hunit P₀ hsource
  -- Work in the normalizing frame itself; the moving lift has already
  -- been accounted for in G, P₀ and b₁.
  let F : ∀ (y : Y) (s : ℝ), E.Fiber (γ y s) ≃ₗᵢ[ℂ] SU2Model :=
    fun y s => R (γ y s)
  let D := fun y s => op.symm
    (((F y s).symm.trans (R (γ y s))).toContinuousLinearEquiv.toContinuousLinearMap)
  have hD : ∀ y s, D y s = 1 :=
    fun y s => same_frame_matrix op (R (γ y s))
  have htransition := constant_transition_estimate τ I₀ D hD L P₀ happ
  have hrep : ∀ n y, ∀ᶠ s in 𝓝[I₀] (τ y), ∀ ξ,
      op (G n y s) (F y s ξ) = F y s (f n (γ y s) ξ) := by
    intro n y
    exact ((hT y).2.2.2.1 n).filter_mono nhdsWithin_le_nhds
  unfold SameAtomChartEquations
  exact ⟨F, fun _ => 0, G, P₀, b₁, L,
    htransition.1, hrep, heq.1, heq.2, htransition.2, hcut⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheActualLocalTransportOnTheFiniteLoopPatchesGivesTheSameAtomChartEquations
