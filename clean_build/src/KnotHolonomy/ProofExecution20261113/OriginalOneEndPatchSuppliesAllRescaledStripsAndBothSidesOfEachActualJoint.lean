import KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingChartVelocityInAnEndFrameHasOneIntrinsicLimitAtEveryJoint
import KnotHolonomy.ProofExecution20261113.OriginalTimeRescalingOnThePhysicalPathReadsTheUnscaledCutColumnAtEveryActualApproximation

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
set_option maxHeartbeats 530000000
set_option maxRecDepth 108000
set_option synthInstance.maxHeartbeats 3900000
open OriginalTheSameMovingChartVelocityInAnEndFrameHasOneIntrinsicLimitAtEveryJoint
open private time_direction_is_scaled_path_velocity restrict_gauge_to_time
  from KnotHolonomy.ProofExecution20261113.OriginalTimeRescalingOnThePhysicalPathReadsTheUnscaledCutColumnAtEveryActualApproximation
set_option maxHeartbeats 595000000
set_option maxRecDepth 124000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneEndPatchSuppliesAllRescaledStripsAndBothSidesOfEachActualJoint

universe u

theorem both_the_rescaled_errors_and_the_common_intrinsic_joint_equation_hold_on_each_actual_end_patch :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (θ : P S → ℝ),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ (T : P S → Matrix2)
      (C₀ : ASDConfiguration.SmoothSU2Connection E → ∀ p : P S, TangentSpace (𝓡 4) p → Matrix2),
    ∀ (a : P S) (D : Set (Model 4)) (D₀ : ℝ),
    let χ := extChartAt (𝓡 4) a
    let ψ := χ.symm
    let O := χ.source ∩ χ ⁻¹' D
    IsOpen D → D ⊆ χ.target → 0 ≤ D₀ →
    (∀ p ∈ O, T p ∈ SU2 ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ T p ∧
      ∀ A v, C₀ A p v = (T p * cutColumnMatrix E X.frameChart θ A p v -
        mvfderiv (𝓡 4) T p v) * star (T p)) →
    (∀ A, ∀ p ∈ O, ∀ (s : ℝ) (v : TangentSpace (𝓡 4) p),
      C₀ A p (s • v) = s • C₀ A p v) →
    ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (Y : Model 4 → Model 4) (V : Set (Model 4))
      (P₀ : Model 4 × H → Model 4 →L[ℝ] Matrix2),
    MapsTo Y D V →
    (∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (U : Set F) (φ : F → Model 4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U D →
        ContDiffOn ℝ ∞ (Y ∘ φ) U ∧
        ContDiffOn ℝ ∞ (fun w : F × H =>
          (P₀ (φ w.1, w.2)).comp (fderiv ℝ φ w.1)) (U ×ˢ Set.univ)) →
    (∀ (W K : Set (Model 4)) (γ : Model 4 → P S),
    let φ := χ ∘ γ
    let q := Y ∘ φ
    let P₁ := fun w : Model 4 × H => (P₀ (φ w.1, w.2)).comp (fderiv ℝ φ w.1)
    IsOpen W → IsCompact K → K ⊆ W →
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ γ W → MapsTo γ W O →
    ContDiffOn ℝ ∞ q W ∧ MapsTo q W V ∧ ContDiffOn ℝ ∞ P₁ (W ×ˢ Set.univ) ∧
    ∀ (g g₁ : P S → SU2) (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (δ : ℕ → ℝ) (f : Model 4 → H),
    let L := fun z => P₀ (z, f (Y z))
    let G := fun z => (g (ψ z) : Matrix2)
    let R := fun (p : P S) (u : TangentSpace (𝓡 4) p) m => cutColumnMatrix E X.frameChart θ (A m) p u
    (∀ m, 0 ≤ δ m) →
    (∀ p ∈ O, (g₁ p : Matrix2) = (g p : Matrix2) * star (T p)) →
    (∀ z ∈ D, DifferentiableAt ℝ G z ∧
      ∀ v : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ∃ M : Matrix2,
          fderiv ℝ G z v = G z * M - L z v * G z ∧
          (∀ m, ‖R (ψ z) u m - M‖ ≤ D₀ * (∑ j : Fin 4, ‖v j‖) * δ m) ∧
          Tendsto (R (ψ z) u) atTop (𝓝 M) ∧ limUnder atTop (R (ψ z) u) = M) →
    let U₁ := fun x => (g₁ (γ x) : Matrix2)
    let R₀ := fun x (h : Model 4) =>
      let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) γ x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm h)
      limUnder atTop (fun n => C₀ (A n) (γ x) u)
    ∀ x ∈ K, DifferentiableAt ℝ U₁ x ∧ ∀ h : Model 4,
      fderiv ℝ U₁ x h = U₁ x * R₀ x h - P₁ (x, f (q x)) h * U₁ x) ∧
    ∀ (path : Model 4 → ℝ → P S) (s : ℝ → ℝ) (speed : ℝ)
      (K : Set (Model 4)) (Z : Set (Model 4 × ℝ)),
    let I₀ := Icc (0 : ℝ) 1
    let γ := fun y : Model 4 × ℝ => path y.1 (s y.2)
    let φ := χ ∘ γ
    let q := Y ∘ φ
    let P₁ := fun w : (Model 4 × ℝ) × H => (P₀ (φ w.1, w.2)).comp (fderiv ℝ φ w.1)
    (∀ r, HasDerivAt s speed r) →
    IsCompact K → IsOpen Z → K ×ˢ I₀ ⊆ Z →
    (∀ x ∈ K, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (path x)) →
    ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ γ Z → MapsTo γ Z O →
    ContDiffOn ℝ ∞ q Z ∧ MapsTo q Z V ∧ ContDiffOn ℝ ∞ P₁ (Z ×ˢ Set.univ) ∧
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g g₁ : P S → SU2) (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (δ : ℕ → ℝ) (f : Model 4 → H),
    let L := fun z => P₀ (z, f (Y z))
    let G := fun z => (g (ψ z) : Matrix2)
    let R := fun (p : P S) (u : TangentSpace (𝓡 4) p) m => cutColumnMatrix E X.frameChart θ (A m) p u
    (∀ m, 0 ≤ δ m) →
    (∀ p ∈ O, (g₁ p : Matrix2) = (g p : Matrix2) * star (T p)) →
    (∀ z ∈ D, DifferentiableAt ℝ G z ∧
      ∀ v : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ∃ M : Matrix2,
          fderiv ℝ G z v = G z * M - L z v * G z ∧
          (∀ m, ‖R (ψ z) u m - M‖ ≤ D₀ * (∑ j : Fin 4, ‖v j‖) * δ m) ∧
          Tendsto (R (ψ z) u) atTop (𝓝 M) ∧ limUnder atTop (R (ψ z) u) = M) →
    let F := fun x r => (g₁ (path x (s r)) : Matrix2)
    let P₂ := fun n x r => C₀ (A n) (path x r) (realCurveTangent (𝓡 4) (path x) r)
    ∀ x ∈ K, ∀ r ∈ I₀, ∃ M : Matrix2,
      HasDerivWithinAt (F x)
        (F x r * M - P₁ ((x,r), f (q (x,r))) (0,1) * F x r) I₀ r ∧
      ∀ n, ‖speed • P₂ n x (s r) - M‖ ≤ C * δ n := by
  intro Knot disk ν omega S X θ E T C₀ a D D₀ χ ψ O hD htarget hD₀ hT hscale
    H instH instSpace instFin Y V P₀ hY hsmooth
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  constructor
  · intro W K γ φ q P₁ hW hK hKW hγ hmaps
    obtain ⟨hφ, hφD, hbound⟩ :=
      the_same_physical_gauge_relative_to_the_end_frame_has_the_exact_intrinsic_limit_on_any_parameter
        S X θ T C₀ a D D₀ hD htarget hD₀ hT W K γ hW hK hKW hγ hmaps
    obtain ⟨hq, hP⟩ := hsmooth W φ hW hφ hφD
    refine ⟨hq, hY.comp hφD, hP, ?_⟩
    intro g g₁ A δ f L G R hδ hg hread U₁ R₀ x hx
    obtain ⟨_, _, hfor⟩ := hbound 0
    obtain ⟨hd, hdir⟩ := hfor g g₁ A δ L hδ hg hread x hx
    exact ⟨hd, fun h => (hdir h).1⟩
  · intro path s speed K Z I₀ γ φ q P₁ hs hK hZ hstrip hpath hγ hmaps
    let B := K ×ˢ I₀
    have hB : IsCompact B := hK.prod isCompact_Icc
    obtain ⟨hφ, hφD, hbound⟩ :=
      the_same_physical_gauge_relative_to_the_end_frame_has_the_exact_intrinsic_limit_on_any_parameter
        S X θ T C₀ a D D₀ hD htarget hD₀ hT Z B γ hZ hB hstrip hγ hmaps
    obtain ⟨hq, hP⟩ := hsmooth Z φ hZ hφ hφD
    let e : Model 4 × ℝ := (0,1)
    obtain ⟨C, hC, hfor⟩ := hbound e
    refine ⟨hq, hY.comp hφD, hP, C, hC, ?_⟩
    intro g g₁ A δ f L G R hδ hg hread F P₂ x hx r hr
    have hmem : (x,r) ∈ B := ⟨hx, hr⟩
    have hpoint : (x,r) ∈ Z := hstrip hmem
    have hγat : MDifferentiableAt 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) γ (x,r) :=
      (hγ.contMDiffAt (hZ.mem_nhds hpoint)).mdifferentiableAt (by simp)
    have hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (path x) (s r) :=
      (hpath x hx (s r)).mdifferentiableAt (by simp)
    let u := mfderiv 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) γ (x,r)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x,r)).symm e)
    let v := realCurveTangent (𝓡 4) (path x) (s r)
    have hu : u = speed • v :=
      time_direction_is_scaled_path_velocity path s speed x r (hs r) hp hγat
    let Q := fun n => C₀ (A n) (γ (x,r)) u
    have hQ (n : ℕ) : Q n = speed • P₂ n x (s r) := by
      calc
        Q n = C₀ (A n) (γ (x,r)) (speed • v) :=
          congrArg (C₀ (A n) (γ (x,r))) hu
        _ = speed • P₂ n x (s r) := hscale (A n) _ (hmaps hpoint) speed v
    let U := fun y => (g₁ (γ y) : Matrix2)
    let M := limUnder atTop Q
    obtain ⟨hd, hdir⟩ := hfor g g₁ A δ L hδ hg hread (x,r) hmem
    obtain ⟨heq, _, herr⟩ := hdir e
    refine ⟨M, ?_, ?_⟩
    · exact restrict_gauge_to_time U x r I₀
        (F x r * M - P₁ ((x,r), f (q (x,r))) e * F x r) hd heq
    · intro n
      rw [← hQ n]
      exact herr rfl n

end KnotHolonomy.ProofExecution20261113.OriginalOneEndPatchSuppliesAllRescaledStripsAndBothSidesOfEachActualJoint
