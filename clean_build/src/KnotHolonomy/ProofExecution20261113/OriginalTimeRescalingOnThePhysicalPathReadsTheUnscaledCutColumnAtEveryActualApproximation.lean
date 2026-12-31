import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeVelocityOnACompactParameterSetIsReadByTheIdenticalCutColumnLimitInEveryLift
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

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
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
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
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open B2853ActualLoopImageCutoffs
set_option maxHeartbeats 261000000
set_option maxRecDepth 77000
set_option synthInstance.maxHeartbeats 3100000
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalTheActualGaugeVelocityOnACompactParameterSetIsReadByTheIdenticalCutColumnLimitInEveryLift
set_option maxHeartbeats 331000000
set_option maxRecDepth 97000

namespace KnotHolonomy.ProofExecution20261113.OriginalTimeRescalingOnThePhysicalPathReadsTheUnscaledCutColumnAtEveryActualApproximation

universe u

section TimeVelocity

/-- Differentiate the time inclusion in the product model. -/
private theorem time_inclusion_derivative
    (x : Model 4) (r : ℝ) :
    HasDerivAt (fun t : ℝ => (x, t)) ((0, 1) : Model 4 × ℝ) r :=
  (hasDerivAt_const r x).prodMk (hasDerivAt_id' r)

/-- Reading a differentiable model-valued curve in its actual target tangent
space returns the ordinary derivative transported to that space. -/
private theorem model_unit_velocity
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ℝ → Y) (r : ℝ) (v : Y) (hf : HasDerivAt f v r) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Y) f r
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm 1) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f r)).symm v := by
  have hunit : fderiv ℝ f r 1 = v := by
    exact hf.deriv
  rw [mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, hunit]

variable {N : Type u} [TopologicalSpace N] [ChartedSpace (Model 4) N]

/-- The path derivative is supplied at the actual time s r. The speed
multiplies the unit tangent there, before the path differential acts. -/
private theorem rescaled_curve_velocity
    (p : ℝ → N) (s : ℝ → ℝ) (speed r : ℝ)
    (hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) p (s r))
    (hs : HasDerivAt s speed r) :
    realCurveTangent (𝓡 4) (p ∘ s) r =
      speed • realCurveTangent (𝓡 4) p (s r) := by
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm 1
  let e' := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s r)).symm 1
  let J := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s r)).symm
  let T := mfderiv 𝓘(ℝ, ℝ) (𝓡 4) p (s r)
  have htime : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s r e = speed • e' := by
    calc
      _ = J speed := model_unit_velocity s r speed hs
      _ = J (speed • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = speed • e' := map_smul J speed (1 : ℝ)
  have hcomp := mfderiv_comp r hp hs.differentiableAt.mdifferentiableAt
  calc
    realCurveTangent (𝓡 4) (p ∘ s) r =
        T (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s r e) :=
      congrArg (fun op => op e) hcomp
    _ = T (speed • e') := congrArg (fun b => T b) htime
    _ = speed • T e' := map_smul T speed e'

/-- View the same real curve first as the restriction of the two-variable
parameter and then as the original path composed with the time function.
The base points of both tangent spaces agree by reduction. -/
private theorem time_direction_is_scaled_path_velocity
    (path : Model 4 → ℝ → N) (s : ℝ → ℝ) (speed : ℝ)
    (x : Model 4) (r : ℝ) :
    let γ := fun y : Model 4 × ℝ => path y.1 (s y.2)
    HasDerivAt s speed r →
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (path x) (s r) →
    MDifferentiableAt 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) γ (x,r) →
    mfderiv 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) γ (x,r)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x,r)).symm (0,1)) =
      speed • realCurveTangent (𝓡 4) (path x) (s r) := by
  intro γ hs hp hγ
  let ι := fun t : ℝ => (x,t)
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm 1
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x,r)).symm (0,1)
  let T := mfderiv 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) γ (x,r)
  have hi : HasDerivAt ι (0,1) r := time_inclusion_derivative x r
  have hγi : MDifferentiableAt 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) γ (ι r) := hγ
  have hw : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4 × ℝ) ι r e = w :=
    model_unit_velocity ι r (0,1) hi
  have hcomp := mfderiv_comp r hγi hi.differentiableAt.mdifferentiableAt
  have hslice :
      realCurveTangent (𝓡 4) (γ ∘ ι) r =
        T (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4 × ℝ) ι r e) :=
    congrArg (fun op => op e) hcomp
  calc
    T w = T (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4 × ℝ) ι r e) :=
      congrArg (fun b => T b) hw.symm
    _ = realCurveTangent (𝓡 4) (γ ∘ ι) r := hslice.symm
    _ = realCurveTangent (𝓡 4) (path x ∘ s) r := rfl
    _ = speed • realCurveTangent (𝓡 4) (path x) (s r) :=
      rescaled_curve_velocity (path x) s speed r hp hs

/-- Restriction to the closed interval is performed after differentiation
of the matrix reading on the open set around the time slice. -/
private theorem restrict_gauge_to_time
    (H : Model 4 × ℝ → Matrix2) (x : Model 4) (r : ℝ)
    (I₀ : Set ℝ) (B : Matrix2)
    (hH : DifferentiableAt ℝ H (x,r))
    (heq : fderiv ℝ H (x,r) (0,1) = B) :
    HasDerivWithinAt (fun t => H (x,t)) B I₀ r := by
  let ι := fun t : ℝ => (x,t)
  have hDH : HasFDerivAt H (fderiv ℝ H (x,r)) (ι r) := hH.hasFDerivAt
  have hι : HasDerivAt ι (0,1) r := time_inclusion_derivative x r
  have hfull : HasDerivAt (H ∘ ι) (fderiv ℝ H (x,r) (0,1)) r :=
    hDH.comp_hasDerivAt r hι
  rw [heq] at hfull
  exact hfull.hasDerivWithinAt

end TimeVelocity

theorem a_smooth_time_piece_supplies_the_required_gauge_derivative_and_the_uniform_error_with_the_exact_speed :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (θ : P S → ℝ),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ (a : P S) (D : Set (Model 4)) (D₀ : ℝ),
    let χ := extChartAt (𝓡 4) a
    let ψ := χ.symm
    let O := χ.source ∩ χ ⁻¹' D
    IsOpen D → D ⊆ χ.target → 0 ≤ D₀ →
    ∀ (i : Fin X.arity) (z : Model 4 → Model 4) (s : ℝ → ℝ) (speed : ℝ)
      (K : Set (Model 4)) (Z : Set (Model 4 × ℝ)),
    let I₀ := Icc (0 : ℝ) 1
    let path := fun (x : Model 4) (r : ℝ) => X.Q i (z x,r)
    let γ := fun y : Model 4 × ℝ => path y.1 (s y.2)
    let φ := χ ∘ γ
    (∀ r, HasDerivAt s speed r) →
    IsCompact K → IsOpen Z → K ×ˢ I₀ ⊆ Z →
    ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ γ Z → MapsTo γ Z O →
    ContDiffOn ℝ ∞ φ Z ∧ MapsTo φ Z D ∧
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : P S → SU2) (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (δ : ℕ → ℝ) (L : Model 4 → Model 4 →L[ℝ] Matrix2),
    let G := fun z => (g (ψ z) : Matrix2)
    let R := fun (p : P S) (u : TangentSpace (𝓡 4) p) m => cutColumnMatrix E X.frameChart θ (A m) p u
    (∀ m, 0 ≤ δ m) →
    (∀ z ∈ D, DifferentiableAt ℝ G z ∧
      ∀ v : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ∃ M : Matrix2,
          fderiv ℝ G z v = G z * M - L z v * G z ∧
          (∀ m, ‖R (ψ z) u m - M‖ ≤ D₀ * (∑ j : Fin 4, ‖v j‖) * δ m) ∧
          Tendsto (R (ψ z) u) atTop (𝓝 M) ∧ limUnder atTop (R (ψ z) u) = M) →
    let F := fun x r => (g (path x (s r)) : Matrix2)
    let P₂ := fun m x r => R (path x r) (realCurveTangent (𝓡 4) (path x) r) m
    ∀ x ∈ K, ∀ r ∈ I₀, ∃ M : Matrix2,
      HasDerivWithinAt (F x)
        (F x r * M - L (φ (x,r)) (fderiv ℝ φ (x,r) (0,1)) * F x r) I₀ r ∧
      ∀ m, ‖speed • P₂ m x (s r) - M‖ ≤ C * δ m := by
  intro Knot disk ν omega S X θ E a D D₀ χ ψ O hD htarget hD₀
    i z s speed K Z I₀ path γ φ hs hK hZ hstrip hγ hmaps
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let B := K ×ˢ I₀
  have hB : IsCompact B := hK.prod isCompact_Icc
  obtain ⟨hφ, hφD, hbound⟩ :=
    the_common_physical_gauge_equation_pulls_back_to_any_smooth_parameter_with_its_actual_velocity_limit
      S X θ a D D₀ hD htarget hD₀ Z B γ hZ hB hstrip hγ hmaps
  let e : Model 4 × ℝ := (0,1)
  obtain ⟨C, hC, hfor⟩ := hbound e
  refine ⟨hφ, hφD, C, hC, ?_⟩
  intro g A δ L G R hδ hread F P₂ x hx r hr
  have hmem : (x,r) ∈ B := ⟨hx, hr⟩
  have hpoint : (x,r) ∈ Z := hstrip hmem
  have hγat : MDifferentiableAt 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) γ (x,r) :=
    (hγ.contMDiffAt (hZ.mem_nhds hpoint)).mdifferentiableAt (by simp)
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ (path x) :=
    X.smoothSlices i (z x)
  have hpath : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (path x) (s r) :=
    (hsmooth (s r)).mdifferentiableAt (by simp)
  let u := mfderiv 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) γ (x,r)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x,r)).symm e)
  let v := realCurveTangent (𝓡 4) (path x) (s r)
  have hu : u = speed • v :=
    time_direction_is_scaled_path_velocity path s speed x r (hs r) hpath hγat
  have hcolumns : ∀ m, R (γ (x,r)) u m = speed • P₂ m x (s r) := by
    intro m
    let T := cutColumnMatrix E X.frameChart θ (A m) (path x (s r))
    calc
      R (γ (x,r)) u m = T u := rfl
      _ = T (speed • v) := congrArg (fun b => T b) hu
      _ = speed • T v := map_smul T speed v
      _ = speed • P₂ m x (s r) := rfl
  let H := fun y => (g (γ y) : Matrix2)
  let M := limUnder atTop (R (γ (x,r)) u)
  obtain ⟨hH, hdir⟩ := hfor g A δ L hδ hread (x,r) hmem
  obtain ⟨heq, _hlim, herr⟩ := hdir e
  refine ⟨M, ?_, ?_⟩
  · exact restrict_gauge_to_time H x r I₀
      (F x r * M - L (φ (x,r)) (fderiv ℝ φ (x,r) e) * F x r) hH heq
  · intro m
    rw [← hcolumns m]
    exact herr rfl m

end KnotHolonomy.ProofExecution20261113.OriginalTimeRescalingOnThePhysicalPathReadsTheUnscaledCutColumnAtEveryActualApproximation
