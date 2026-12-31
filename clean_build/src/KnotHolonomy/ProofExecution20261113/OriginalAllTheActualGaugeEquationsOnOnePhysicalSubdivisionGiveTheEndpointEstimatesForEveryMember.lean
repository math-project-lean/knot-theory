import KnotHolonomy.ProofExecution20261113.OriginalUniformCompletePathControlFromCompactInteriorFieldBoundsOnArbitraryPieceAndJointCharts
import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeVelocityOnACompactParameterSetIsReadByTheIdenticalCutColumnLimitInEveryLift
import KnotHolonomy.ProofExecution20261113.OriginalTimeRescalingOnThePhysicalPathReadsTheUnscaledCutColumnAtEveryActualApproximation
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
open OriginalUniformCompletePathControlFromCompactInteriorFieldBoundsOnArbitraryPieceAndJointCharts OriginalTimeRescalingOnThePhysicalPathReadsTheUnscaledCutColumnAtEveryActualApproximation
set_option maxHeartbeats 621000000
set_option maxRecDepth 135000
set_option synthInstance.maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllTheActualGaugeEquationsOnOnePhysicalSubdivisionGiveTheEndpointEstimatesForEveryMember

universe u

private theorem smooth_chart_reads_on_parameter_domain :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (_X : Atom S) (_θ : P S → ℝ),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ {Λ : Type u} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (c : Λ → P S) (D V : Λ → Set (Model 4)) (D₀ : Λ → ℝ)
      (Y : Λ → Model 4 → Model 4)
      (P₀ : Λ → Model 4 × H → Model 4 →L[ℝ] Matrix2),
    let χ := fun j => extChartAt (𝓡 4) (c j)
    let O := fun j => (χ j).source ∩ (χ j) ⁻¹' D j
    (∀ j, IsOpen (D j) ∧ D j ⊆ (χ j).target ∧ 0 ≤ D₀ j ∧ MapsTo (Y j) (D j) (V j) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (U : Set F) (φ : F → Model 4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U (D j) →
        ContDiffOn ℝ ∞ (Y j ∘ φ) U ∧
        ContDiffOn ℝ ∞ (fun w : F × H =>
          (P₀ j (φ w.1, w.2)).comp (fderiv ℝ φ w.1)) (U ×ˢ Set.univ)) →
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (j : Λ) (W B : Set F) (γ : F → P S),
    let φ := χ j ∘ γ
    IsOpen W → IsCompact B → B ⊆ W →
    ContMDiffOn 𝓘(ℝ, F) (𝓡 4) ∞ γ W → MapsTo γ W (O j) →
    ContDiffOn ℝ ∞ (Y j ∘ φ) W ∧ MapsTo (Y j ∘ φ) W (V j) ∧
      ContDiffOn ℝ ∞ (fun w : F × H =>
        (P₀ j (φ w.1, w.2)).comp (fderiv ℝ φ w.1)) (W ×ˢ Set.univ) := by
  intro Knot disk ν omega S X θ Λ H _ _ _ c D V D₀ Y P₀ χ O hdata
    F _ _ j W B γ φ ho hc hsub hγ hmap
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨hd, ht, hpos, hY, hcomp⟩ := hdata j
  obtain ⟨hφ, hφD, _⟩ :=
    the_common_physical_gauge_equation_pulls_back_to_any_smooth_parameter_with_its_actual_velocity_limit
      S X θ (c j) (D j) (D₀ j) hd ht hpos W B γ ho hc hsub hγ hmap
  obtain ⟨hs, hp⟩ := hcomp W φ ho hφ hφD
  exact ⟨hs, hY.comp hφD, hp⟩

private theorem joint_equation_in_one_chart :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (θ : P S → ℝ),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ {Λ : Type u} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (c : Λ → P S) (D V : Λ → Set (Model 4)) (D₀ : Λ → ℝ)
      (Y : Λ → Model 4 → Model 4)
      (P₀ : Λ → Model 4 × H → Model 4 →L[ℝ] Matrix2),
    let χ := fun j => extChartAt (𝓡 4) (c j)
    let O := fun j => (χ j).source ∩ (χ j) ⁻¹' D j
    (∀ j, IsOpen (D j) ∧ D j ⊆ (χ j).target ∧ 0 ≤ D₀ j ∧ MapsTo (Y j) (D j) (V j) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (U : Set F) (φ : F → Model 4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U (D j) →
        ContDiffOn ℝ ∞ (Y j ∘ φ) U ∧
        ContDiffOn ℝ ∞ (fun w : F × H =>
          (P₀ j (φ w.1, w.2)).comp (fderiv ℝ φ w.1)) (U ×ˢ Set.univ)) →
    ∀ (a : Λ → ℕ → Model 4 → H) (m : ℕ) (g : Λ → P S → SU2)
      (A : ℕ → ASDConfiguration.SmoothSU2Connection E) (δ : ℕ → ℝ),
    let R := fun (q : P S) (u : TangentSpace (𝓡 4) q) n => cutColumnMatrix E X.frameChart θ (A n) q u
    (∀ n, 0 ≤ δ n) →
    (∀ j,
      let ψ := (χ j).symm
      let G := fun w => (g j (ψ w) : Matrix2)
      let L := fun w => P₀ j (w, a j m (Y j w))
      ∀ z ∈ D j, DifferentiableAt ℝ G z ∧
      ∀ v : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ∃ M : Matrix2,
          fderiv ℝ G z v = G z * M - L z v * G z ∧
          (∀ m, ‖R (ψ z) u m - M‖ ≤ D₀ j * (∑ j : Fin 4, ‖v j‖) * δ m) ∧
          Tendsto (R (ψ z) u) atTop (𝓝 M) ∧ limUnder atTop (R (ψ z) u) = M) →
    ∀ (j : Λ) (W K : Set (Model 4)) (γ : Model 4 → P S),
    let φ := χ j ∘ γ
    let q := Y j ∘ φ
    let Q := fun w : Model 4 × H => (P₀ j (φ w.1, w.2)).comp (fderiv ℝ φ w.1)
    let R₀ := fun x (h : Model 4) =>
      let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) γ x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm h)
      limUnder atTop (R (γ x) u)
    let f := fun y => (g j (γ y)).val
    IsOpen W → IsCompact K → K ⊆ W →
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ γ W → MapsTo γ W (O j) →
    ∀ x ∈ K, DifferentiableAt ℝ f x ∧ ∀ h : Model 4,
      fderiv ℝ f x h = f x * R₀ x h - Q (x, a j m (q x)) h * f x := by
  intro Knot disk ν omega S X θ E Λ H _ _ _ c D V D₀ Y P₀ χ O hdata
    a m g A δ R hδ hread j W K γ φ q Q R₀ f ho hc hsub hγ hmap
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨hd, ht, hpos, _, _⟩ := hdata j
  obtain ⟨_, _, hbound⟩ :=
    the_common_physical_gauge_equation_pulls_back_to_any_smooth_parameter_with_its_actual_velocity_limit
      S X θ (c j) (D j) (D₀ j) hd ht hpos W K γ ho hc hsub hγ hmap
  obtain ⟨_, _, hfor⟩ := hbound 0
  let L := fun w => P₀ j (w, a j m (Y j w))
  intro x hx
  obtain ⟨hdf, hdir⟩ := hfor (g j) A δ L hδ (hread j) x hx
  refine ⟨hdf, ?_⟩
  intro h
  exact (hdir h).1

private theorem time_equation_in_one_chart :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (θ : P S → ℝ),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ {Λ : Type u} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (c : Λ → P S) (D V : Λ → Set (Model 4)) (D₀ : Λ → ℝ)
      (Y : Λ → Model 4 → Model 4)
      (P₀ : Λ → Model 4 × H → Model 4 →L[ℝ] Matrix2),
    let χ := fun j => extChartAt (𝓡 4) (c j)
    let O := fun j => (χ j).source ∩ (χ j) ⁻¹' D j
    (∀ j, IsOpen (D j) ∧ D j ⊆ (χ j).target ∧ 0 ≤ D₀ j ∧ MapsTo (Y j) (D j) (V j) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (U : Set F) (φ : F → Model 4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U (D j) →
        ContDiffOn ℝ ∞ (Y j ∘ φ) U ∧
        ContDiffOn ℝ ∞ (fun w : F × H =>
          (P₀ j (φ w.1, w.2)).comp (fderiv ℝ φ w.1)) (U ×ˢ Set.univ)) →
    ∀ (a : Λ → ℕ → Model 4 → H) (m : ℕ) (g : Λ → P S → SU2)
      (A : ℕ → ASDConfiguration.SmoothSU2Connection E) (δ : ℕ → ℝ),
    let R := fun (q : P S) (u : TangentSpace (𝓡 4) q) n => cutColumnMatrix E X.frameChart θ (A n) q u
    (∀ n, 0 ≤ δ n) →
    (∀ j,
      let ψ := (χ j).symm
      let G := fun w => (g j (ψ w) : Matrix2)
      let L := fun w => P₀ j (w, a j m (Y j w))
      ∀ z ∈ D j, DifferentiableAt ℝ G z ∧
      ∀ v : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ∃ M : Matrix2,
          fderiv ℝ G z v = G z * M - L z v * G z ∧
          (∀ m, ‖R (ψ z) u m - M‖ ≤ D₀ j * (∑ j : Fin 4, ‖v j‖) * δ m) ∧
          Tendsto (R (ψ z) u) atTop (𝓝 M) ∧ limUnder atTop (R (ψ z) u) = M) →
    ∀ (j : Λ) (k : Fin X.arity) (z : Model 4 → Model 4) (s : ℝ → ℝ)
      (speed : ℝ) (K : Set (Model 4)) (Z : Set (Model 4 × ℝ)),
    let I₀ := Icc (0 : ℝ) 1
    let path := fun (x : Model 4) (r : ℝ) => X.Q k (z x,r)
    let γ := fun y : Model 4 × ℝ => path y.1 (s y.2)
    let φ := χ j ∘ γ
    let q := Y j ∘ φ
    let Q := fun w : (Model 4 × ℝ) × H =>
      (P₀ j (φ w.1, w.2)).comp (fderiv ℝ φ w.1)
    let B := fun x r => Q ((x,r), a j m (q (x,r))) (0,1)
    let F := fun x r => (g j (path x (s r)) : Matrix2)
    let P₂ := fun n x r => R (path x r) (realCurveTangent (𝓡 4) (path x) r) n
    (∀ r, HasDerivAt s speed r) →
    IsCompact K → IsOpen Z → K ×ˢ I₀ ⊆ Z →
    ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ γ Z → MapsTo γ Z (O j) →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x ∈ K, ∀ r ∈ I₀, ∃ M : Matrix2,
      HasDerivWithinAt (F x) (F x r * M - B x r * F x r) I₀ r ∧
      ∀ n, ‖speed • P₂ n x (s r) - M‖ ≤ C₀ * δ n := by
  intro Knot disk ν omega S X θ E Λ H _ _ _ c D V D₀ Y P₀ χ O hdata
    a m g A δ R hδ hread j k z s speed K Z I₀ path γ φ q Q B F P₂
    hs hc ho hsub hγ hmap
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨hd, ht, hpos, _, _⟩ := hdata j
  obtain ⟨_, _, C₀, hC₀, hfor⟩ :=
    a_smooth_time_piece_supplies_the_required_gauge_derivative_and_the_uniform_error_with_the_exact_speed
      S X θ (c j) (D j) (D₀ j) hd ht hpos k z s speed K Z hs hc ho hsub hγ hmap
  let L := fun w => P₀ j (w, a j m (Y j w))
  exact ⟨C₀, hC₀, hfor (g j) A δ L hδ (hread j)⟩

theorem one_physical_subdivision_supplies_the_analytic_bound_for_all_connections_and_the_actual_two_endpoint_actions :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (θ : P S → ℝ),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ {Λ : Type u} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (c : Λ → P S) (D V : Λ → Set (Model 4)) (D₀ : Λ → ℝ)
      (Y : Λ → Model 4 → Model 4)
      (P₀ : Λ → Model 4 × H → Model 4 →L[ℝ] Matrix2),
    let χ := fun j => extChartAt (𝓡 4) (c j)
    let O := fun j => (χ j).source ∩ (χ j) ⁻¹' D j
    (∀ j, IsOpen (D j) ∧ D j ⊆ (χ j).target ∧ 0 ≤ D₀ j ∧ MapsTo (Y j) (D j) (V j) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (U : Set F) (φ : F → Model 4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U (D j) →
        ContDiffOn ℝ ∞ (Y j ∘ φ) U ∧
        ContDiffOn ℝ ∞ (fun w : F × H =>
          (P₀ j (φ w.1, w.2)).comp (fderiv ℝ φ w.1)) (U ×ˢ Set.univ)) →
    ∀ (p : ℝ), 0 < p → p ≤ 1 →
    ∀ (a : Λ → ℕ → Model 4 → H) (nextStep : Prop),
      let control := fun (L : ℝ) (W : Set (Model 4)) (a : Model 4 → H) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p)
      (∀ j (U : Set (Model 4)), IsCompact U → U ⊆ V j →
        ∀ᶠ L : ℝ in atTop, ∀ n, control L U (a j n)) →
    ∀ (K : Set (Model 4)) (k : Fin X.arity) (z : Model 4 → Model 4)
      (b : Λ) (N : ℕ) (t : ℕ → ℝ) (i : ℕ → Λ)
      (Z : ℕ → Set (Model 4 × ℝ)) (Ω : ℕ → Set (Model 4)),
    let I₀ := Icc (0 : ℝ) 1
    let path := fun (x : Model 4) (r : ℝ) => X.Q k (z x,r)
        let speed := fun j => t (j+1) - t j
        let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
        let q := fun j (y : Model 4 × ℝ) => path y.1 (s j y.2)
        let left := fun j => Nat.casesOn j b i
        let right := fun j => if j ≤ N then i j else b
        let joint := fun j x => path x (t j)
        IsCompact K → Convex ℝ K → t 0 = 0 → t (N+1) = 1 →
        (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
          MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) →
        (∀ j ≤ N, IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
          ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) ∧ MapsTo (q j) (Z j) (O (i j))) →
        (∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
          ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (joint j) (Ω j) ∧
          MapsTo (joint j) (Ω j) (O (left j)) ∧ MapsTo (joint j) (Ω j) (O (right j))) →
    ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ J : Set (Model 4), (∀ x ∈ J, ∀ h : Model 4, ‖h‖ ≤ 2*d → x+h ∈ K) →
    ∀ (m : ℕ) (g : Λ → P S → SU2) (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (δ : ℕ → ℝ) (U : ℕ → Model 4 → ℝ → Matrix2),
    let R := fun (q : P S) (u : TangentSpace (𝓡 4) q) n => cutColumnMatrix E X.frameChart θ (A n) q u
    let P₂ := fun n x r => R (path x r) (realCurveTangent (𝓡 4) (path x) r) n
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ I₀, U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P₂ n x r * U n x r)) I₀ r) →
    (∀ j,
      let ψ := (χ j).symm
      let G := fun w => (g j (ψ w) : Matrix2)
      let L := fun w => P₀ j (w, a j m (Y j w))
      ∀ z ∈ D j, DifferentiableAt ℝ G z ∧
      ∀ v : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ∃ M : Matrix2,
          fderiv ℝ G z v = G z * M - L z v * G z ∧
          (∀ m, ‖R (ψ z) u m - M‖ ≤ D₀ j * (∑ j : Fin 4, ‖v j‖) * δ m) ∧
          Tendsto (R (ψ z) u) atTop (𝓝 M) ∧ limUnder atTop (R (ψ z) u) = M) →
    let Y := fun n x => (g b (path x 1) : Matrix2) * U n x 1 * star (g b (path x 0) : Matrix2)
    ∃ f : Model 4 → Matrix2,
      (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
          (∀ x ∈ K, ‖f x‖ ≤ 1) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y ^ p) ∧
          (nextStep →
            (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
              ∀ h : Model 4, ‖h‖ ≤ d →
                ‖f (x+h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (1+p)) ∧
            ∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ p) := by
  intro Knot disk ν omega S X θ E Λ H _ _ _ c D V D₀ Y P₀ χ O hdata
    p hp hp1 a nextStep control ha K k z b N t i Z Ω I₀ path speed s q left right joint
    hc hv ht0 ht1 hs hstrip hjoints d hd
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let φ := fun j => χ (i j) ∘ q j
  let φ₀ := fun j => χ (left j) ∘ joint j
  let φ₁ := fun j => χ (right j) ∘ joint j
  let w := fun j => Y (i j) ∘ φ j
  let w₀ := fun j => Y (left j) ∘ φ₀ j
  let w₁ := fun j => Y (right j) ∘ φ₁ j
  let Q := fun j (v : (Model 4 × ℝ) × H) =>
    (P₀ (i j) (φ j v.1, v.2)).comp (fderiv ℝ (φ j) v.1)
  let Q₀ := fun j (v : Model 4 × H) =>
    (P₀ (left j) (φ₀ j v.1, v.2)).comp (fderiv ℝ (φ₀ j) v.1)
  let Q₁ := fun j (v : Model 4 × H) =>
    (P₀ (right j) (φ₁ j v.1, v.2)).comp (fderiv ℝ (φ₁ j) v.1)
  have hZ : ∀ j ≤ N, IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
      ContDiffOn ℝ ∞ (w j) (Z j) ∧ MapsTo (w j) (Z j) (V (i j)) ∧
      ContDiffOn ℝ ∞ (Q j) (Z j ×ˢ Set.univ) := by
    intro j hj
    obtain ⟨ho, hsub, hq, hm⟩ := hstrip j hj
    have hc' : IsCompact (K ×ˢ I₀) := hc.prod isCompact_Icc
    refine ⟨ho, hsub, ?_⟩
    exact smooth_chart_reads_on_parameter_domain S X θ c D V D₀ Y P₀ hdata
      (i j) (Z j) (K ×ˢ I₀) (q j) ho hc' hsub hq hm
  have hΩ : ∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
      ContDiffOn ℝ ∞ (w₀ j) (Ω j) ∧ ContDiffOn ℝ ∞ (w₁ j) (Ω j) ∧
      MapsTo (w₀ j) (Ω j) (V (left j)) ∧ MapsTo (w₁ j) (Ω j) (V (right j)) ∧
      ContDiffOn ℝ ∞ (Q₀ j) (Ω j ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Q₁ j) (Ω j ×ˢ Set.univ) := by
    intro j hj
    obtain ⟨ho, hsub, hq, hl, hr⟩ := hjoints j hj
    obtain ⟨hs₀, hm₀, hQ₀⟩ :=
      smooth_chart_reads_on_parameter_domain S X θ c D V D₀ Y P₀ hdata
        (left j) (Ω j) K (joint j) ho hc hsub hq hl
    obtain ⟨hs₁, hm₁, hQ₁⟩ :=
      smooth_chart_reads_on_parameter_domain S X θ c D V D₀ Y P₀ hdata
        (right j) (Ω j) K (joint j) ho hc hsub hq hr
    exact ⟨ho, hsub, hs₀, hs₁, hm₀, hm₁, hQ₀, hQ₁⟩
  obtain ⟨C, hC, hpath⟩ :=
    the_same_bound_controls_every_connection_index_from_the_finitely_many_actual_chart_images_and_joints
      (E := Model 4) (F := Model 4) (H := H) (Λ := Λ) (T := ULift.{u} (P S))
      V b i N p hp hp1 K hc hv Z w Q hZ Ω w₀ w₁ Q₀ Q₁ hΩ
      a nextStep ha d hd
  refine ⟨C, hC, ?_⟩
  intro J hJ m g A δ U R P₂ hnonneg hδ hU hread Yout
  let liftedPath := fun x r => (ULift.up (path x r) : ULift.{u} (P S))
  let liftedGauge := fun j (y : ULift.{u} (P S)) => g j y.down
  refine hpath J hJ liftedPath t ht0 ht1 hs m liftedGauge ?_ δ P₂ U hnonneg hδ hU ?_
  · intro j hj
    obtain ⟨ho, hsub, hq, hl, hr⟩ := hjoints j hj
    let R₀ := fun x (h : Model 4) =>
      let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (joint j) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm h)
      limUnder atTop (R (joint j x) u)
    refine ⟨R₀, ?_, ?_⟩
    · exact joint_equation_in_one_chart S X θ c D V D₀ Y P₀ hdata
        a m g A δ hnonneg hread (left j) (Ω j) K (joint j) ho hc hsub hq hl
    · exact joint_equation_in_one_chart S X θ c D V D₀ Y P₀ hdata
        a m g A δ hnonneg hread (right j) (Ω j) K (joint j) ho hc hsub hq hr
  · intro j hj
    obtain ⟨ho, hsub, hq, hm⟩ := hstrip j hj
    obtain ⟨_, _, _, _, _, hs'⟩ := hs j hj
    exact time_equation_in_one_chart S X θ c D V D₀ Y P₀ hdata
      a m g A δ hnonneg hread (i j) k z (s j) (speed j) K (Z j)
      hs' hc ho hsub hq hm

end KnotHolonomy.ProofExecution20261113.OriginalAllTheActualGaugeEquationsOnOnePhysicalSubdivisionGiveTheEndpointEstimatesForEveryMember
