import KnotHolonomy.ProofExecution20261113.OriginalBothOrderBoundsForOneTrueOpenPathWithDifferentEndpointCharts
import KnotHolonomy.ProofExecution20261113.OriginalOneEndPatchSuppliesAllRescaledStripsAndBothSidesOfEachActualJoint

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
open OriginalBothOrderBoundsForOneTrueOpenPathWithDifferentEndpointCharts OriginalOneEndPatchSuppliesAllRescaledStripsAndBothSidesOfEachActualJoint
set_option maxHeartbeats 829000000
set_option maxRecDepth 163000
set_option synthInstance.maxHeartbeats 5600000
set_option synthInstance.maxSize 6400

namespace KnotHolonomy.ProofExecution20261113.OriginalAllOrdersFollowOnTheSameActualEndPathWithTwoDifferentEndpointCharts

universe u

theorem one_true_path_and_its_two_endpoint_actions_have_the_complete_estimates_in_the_common_end_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ {Λ : Type u} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (X : Λ → Atom S) (θ : Λ → P S → ℝ) (T : Λ → P S → Matrix2)
      (C₀ : ASDConfiguration.SmoothSU2Connection E → ∀ p : P S, TangentSpace (𝓡 4) p → Matrix2),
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
    (∀ j, ∀ p ∈ O j, T j p ∈ SU2 ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ (T j) p ∧
      ∀ A v, C₀ A p v = (T j p * cutColumnMatrix E (X j).frameChart (θ j) A p v -
        mvfderiv (𝓡 4) (T j) p v) * star (T j p)) →
    (∀ j A, ∀ p ∈ O j, ∀ (s : ℝ) (v : TangentSpace (𝓡 4) p),
      C₀ A p (s • v) = s • C₀ A p v) →
    ∀ (p : ℝ), 0 < p → p ≤ 1 →
    ∀ (a : Λ → ℕ → Model 4 → H) (nextStep lastStep : Prop),
      let control := fun (L : ℝ) (W : Set (Model 4)) (a : Model 4 → H) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p)
      (∀ j (U : Set (Model 4)), IsCompact U → U ⊆ V j →
        ∀ᶠ L : ℝ in atTop, ∀ n, control L U (a j n)) →
    let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
        (L : ℝ) (W : Set (Model 4)) (p : ℝ) (a : Model 4 → J) =>
      (∀ x ∈ W, ‖a x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
      (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
    let high := fun (L : ℝ) (W : Set (Model 4)) (a : Model 4 → H) =>
      controlled L W 1 a ∧ controlled L W (1/4) a ∧ controlled L W (1/4) (fderiv ℝ a)
    (lastStep → ∀ j (U : Set (Model 4)), IsCompact U → U ⊆ V j →
        ∀ᶠ L : ℝ in atTop, ∀ n, high L U (a j n)) →
    ∀ (K : Set (Model 4)) (path : Model 4 → ℝ → P S)
      (b e : Λ) (N : ℕ) (t : ℕ → ℝ) (i : ℕ → Λ)
      (Z : ℕ → Set (Model 4 × ℝ)) (Ω : ℕ → Set (Model 4)),
    let I₀ := Icc (0 : ℝ) 1
        let speed := fun j => t (j+1) - t j
        let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
        let q := fun j (y : Model 4 × ℝ) => path y.1 (s j y.2)
        let left := fun j => Nat.casesOn j b i
        let right := fun j => if j ≤ N then i j else e
        let joint := fun j x => path x (t j)
        IsCompact K → Convex ℝ K →
        (∀ x ∈ K, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (path x)) → t 0 = 0 → t (N+1) = 1 →
        (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
          MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) →
        (∀ j ≤ N, IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
          ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) ∧ MapsTo (q j) (Z j) (O (i j))) →
        (∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
          ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (joint j) (Ω j) ∧
          MapsTo (joint j) (Ω j) (O (left j)) ∧ MapsTo (joint j) (Ω j) (O (right j))) →
    ∀ d : ℝ, 0 < d → ∃ C C₃ : ℝ, 0 < C ∧ 0 < C₃ ∧
    ∀ J : Set (Model 4), (∀ x ∈ J, ∀ h : Model 4, ‖h‖ ≤ 2*d → x+h ∈ K) →
    ∀ (m : ℕ) (g g₁ : Λ → P S → SU2) (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (δ : ℕ → ℝ) (U : ℕ → Model 4 → ℝ → Matrix2),
    let R := fun j (q : P S) (u : TangentSpace (𝓡 4) q) n => cutColumnMatrix E (X j).frameChart (θ j) (A n) q u
    let P₂ := fun n x r => C₀ (A n) (path x r) (realCurveTangent (𝓡 4) (path x) r)
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ I₀, U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P₂ n x r * U n x r)) I₀ r) →
    (∀ j, ∀ p ∈ O j, (g₁ j p : Matrix2) = (g j p : Matrix2) * star (T j p)) →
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
          (∀ m, ‖R j (ψ z) u m - M‖ ≤ D₀ j * (∑ j : Fin 4, ‖v j‖) * δ m) ∧
          Tendsto (R j (ψ z) u) atTop (𝓝 M) ∧ limUnder atTop (R j (ψ z) u) = M) →
    let diff := fun (f : Model 4 → Matrix2) (x y h : Model 4) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : Model 4 → Matrix2) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : Model 4, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let Y := fun n x => (g₁ e (path x 1) : Matrix2) * U n x 1 * star (g₁ b (path x 0) : Matrix2)
    ∃ f : Model 4 → Matrix2,
      (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
          (∀ x ∈ K, ‖f x‖ ≤ 1) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y ^ p) ∧
          (nextStep →
            (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
              ∀ h : Model 4, ‖h‖ ≤ d →
                ‖f (x+h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (1+p)) ∧
            ∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ p) ∧
          (lastStep → third C₃ f) := by
  intro Knot disk ν omega S E Λ H _ _ _ X θ T C₀ c D V D₀ Y P₀ χ O hdata hT hscale
    p hp hp1 a nextStep lastStep control ha controlled high hhigh K path b e N t i Z Ω
    I₀ speed s q left right joint hc hv hcurve ht0 ht1 hs hstrip hjoints d hd
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  have patch := fun j : Λ =>
    both_the_rescaled_errors_and_the_common_intrinsic_joint_equation_hold_on_each_actual_end_patch
      S (X j) (θ j) (T j) C₀ (c j) (D j) (D₀ j)
      (hdata j).1 (hdata j).2.1 (hdata j).2.2.1 (hT j) (hscale j)
      (Y j) (V j) (P₀ j) (hdata j).2.2.2.1 (hdata j).2.2.2.2
  have strips := fun (j : ℕ) (hj : j ≤ N) =>
    (patch (i j)).2 path (s j) (speed j) K (Z j) (hs j hj).2.2.2.2.2
      hc (hstrip j hj).1 (hstrip j hj).2.1 hcurve (hstrip j hj).2.2.1 (hstrip j hj).2.2.2
  have joinsL := fun (j : ℕ) (hj : j ≤ N+1) =>
    (patch (left j)).1 (Ω j) K (joint j) (hjoints j hj).1 hc (hjoints j hj).2.1
      (hjoints j hj).2.2.1 (hjoints j hj).2.2.2.1
  have joinsR := fun (j : ℕ) (hj : j ≤ N+1) =>
    (patch (right j)).1 (Ω j) K (joint j) (hjoints j hj).1 hc (hjoints j hj).2.1
      (hjoints j hj).2.2.1 (hjoints j hj).2.2.2.2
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
    exact ⟨(hstrip j hj).1, (hstrip j hj).2.1, (strips j hj).1,
      (strips j hj).2.1, (strips j hj).2.2.1⟩
  have hΩ : ∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
      ContDiffOn ℝ ∞ (w₀ j) (Ω j) ∧ ContDiffOn ℝ ∞ (w₁ j) (Ω j) ∧
      MapsTo (w₀ j) (Ω j) (V (left j)) ∧ MapsTo (w₁ j) (Ω j) (V (right j)) ∧
      ContDiffOn ℝ ∞ (Q₀ j) (Ω j ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Q₁ j) (Ω j ×ˢ Set.univ) := by
    intro j hj
    exact ⟨(hjoints j hj).1, (hjoints j hj).2.1, (joinsL j hj).1, (joinsR j hj).1,
      (joinsL j hj).2.1, (joinsR j hj).2.1, (joinsL j hj).2.2.1, (joinsR j hj).2.2.1⟩
  obtain ⟨C, C₃, hC, hC₃, hpath⟩ :=
    one_open_path_with_two_endpoint_charts_has_all_the_low_bounds_and_the_final_mixed_increment
      (E := Model 4) (F := Model 4) (H := H) (Λ := Λ) (T := ULift.{u} (P S))
      V b e i N p hp hp1 K hc hv Z w Q hZ Ω w₀ w₁ Q₀ Q₁ hΩ
      a nextStep lastStep ha hhigh d hd
  refine ⟨C, C₃, hC, hC₃, ?_⟩
  intro J hJ m g g₁ A δ U R P₂ hnonneg hδ hU hg hread diff third Yout
  refine hpath J hJ (fun x r => ULift.up (path x r)) t ht0 ht1 hs m
    (fun j z => g₁ j z.down) ?_ δ P₂ U hnonneg hδ hU ?_
  · intro j hj
    let R₀ := fun x (h : Model 4) =>
      let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (joint j) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm h)
      limUnder atTop (fun n => C₀ (A n) (joint j x) u)
    refine ⟨R₀, ?_, ?_⟩
    · exact (joinsL j hj).2.2.2 (g (left j)) (g₁ (left j)) A δ (a (left j) m)
        hnonneg (hg (left j)) (hread (left j))
    · exact (joinsR j hj).2.2.2 (g (right j)) (g₁ (right j)) A δ (a (right j) m)
        hnonneg (hg (right j)) (hread (right j))
  · intro j hj
    obtain ⟨L, hL, herror⟩ := (strips j hj).2.2.2
    exact ⟨L, hL, herror (g (i j)) (g₁ (i j)) A δ (a (i j) m)
      hnonneg (hg (i j)) (hread (i j))⟩

end KnotHolonomy.ProofExecution20261113.OriginalAllOrdersFollowOnTheSameActualEndPathWithTwoDifferentEndpointCharts
