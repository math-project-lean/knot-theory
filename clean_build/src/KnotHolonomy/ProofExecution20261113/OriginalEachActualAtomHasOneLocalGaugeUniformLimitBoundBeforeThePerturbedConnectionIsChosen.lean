import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalAtomHasOneLocalBoundBeforeAllGaugesFromSequentialBoundsOnEachLoop
import KnotHolonomy.ProofExecution20261113.OriginalTheUnscaledAtomAndAllItsLocalTimeAndJointMapsShareOneOpenPlateau
import KnotHolonomy.ProofExecution20261113.OriginalAllTheActualGaugeEquationsOnOnePhysicalSubdivisionGiveTheEndpointEstimatesForEveryMember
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
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalOneBufferedPlateauReadsTheActualFixedPhysicalAtomAndEveryNearbyUnscaledTransport OriginalTheActualSmoothAtomOnATimeSubdivisionHasAllItsLiftVelocitiesAndCommonEndpointCharts
open private positive_piece_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalControlOfTheActualUniformVelocityLimitFromAllTheCompressedIntervalsIncludingCollapsedPieces
set_option maxHeartbeats 365000000
set_option maxRecDepth 108000
set_option synthInstance.maxHeartbeats 3700000
open OriginalTheSamePhysicalAtomHasOneLocalBoundBeforeAllGaugesFromSequentialBoundsOnEachLoop OriginalTheUnscaledAtomAndAllItsLocalTimeAndJointMapsShareOneOpenPlateau OriginalAllTheActualGaugeEquationsOnOnePhysicalSubdivisionGiveTheEndpointEstimatesForEveryMember
set_option maxHeartbeats 755000000
set_option maxRecDepth 166000
set_option synthInstance.maxHeartbeats 5400000

namespace KnotHolonomy.ProofExecution20261113.OriginalEachActualAtomHasOneLocalGaugeUniformLimitBoundBeforeThePerturbedConnectionIsChosen

universe u

private theorem field_estimates_on_compact_subsets
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (p : ℝ) (nextStep : Prop)
    (V : Set (Model 4)) (B : ℝ) (w : ℕ → Model 4 → H)
    (hw : ∀ n,
      (∀ x ∈ V, ‖w n x‖ ≤ B) ∧
      (∀ x ∈ V, ∀ y ∈ V, ‖w n x - w n y‖ ≤ B * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ V, HasFDerivAt (w n) (fderiv ℝ (w n) x) x ∧ ‖fderiv ℝ (w n) x‖ ≤ B) ∧
        ∀ x ∈ V, ∀ y ∈ V,
          ‖fderiv ℝ (w n) x - fderiv ℝ (w n) y‖ ≤ B * dist x y ^ p))
    (U : Set (Model 4)) (hUV : U ⊆ V) :
    ∀ᶠ L : ℝ in atTop, ∀ n,
      (∀ x ∈ U, ‖w n x‖ ≤ L) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖w n x - w n y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ U, HasFDerivAt (w n) (fderiv ℝ (w n) x) x ∧ ‖fderiv ℝ (w n) x‖ ≤ L) ∧
        ∀ x ∈ U, ∀ y ∈ U,
          ‖fderiv ℝ (w n) x - fderiv ℝ (w n) y‖ ≤ L * dist x y ^ p) := by
  filter_upwards [eventually_ge_atTop B] with L hBL
  intro n
  have hscale : ∀ x y : Model 4, B * dist x y ^ p ≤ L * dist x y ^ p := by
    intro x y
    exact mul_le_mul_of_nonneg_right hBL (Real.rpow_nonneg dist_nonneg _)
  obtain ⟨hval, hosc, hder⟩ := hw n
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (hval x (hUV hx)).trans hBL
  · intro x hx y hy
    exact (hosc x (hUV hx) y (hUV hy)).trans (hscale x y)
  · intro step
    obtain ⟨hD, hdiff⟩ := hder step
    constructor
    · intro x hx
      obtain ⟨hat, hnorm⟩ := hD x (hUV hx)
      exact ⟨hat, hnorm.trans hBL⟩
    · intro x hx y hy
      exact (hdiff x (hUV hx) y (hUV hy)).trans (hscale x y)

private theorem buffered_parameter_sets
    (a : Model 4) (d : ℝ) (hd : 0 < d)
    (K : Set (Model 4))
    (hbuf : ∀ x ∈ Metric.closedBall a d, ∀ h : Model 4, ‖h‖ ≤ d → x+h ∈ K) :
    0 < d / 2 ∧
    (∀ x ∈ Metric.closedBall a d, ∀ h : Model 4, ‖h‖ ≤ 2*(d/2) → x+h ∈ K) ∧
    Metric.ball a d ⊆ K := by
  have hhalf : 0 < d / 2 := half_pos hd
  have hstep : 2 * (d / 2) = d := by ring
  refine ⟨hhalf, ?_, ?_⟩
  · intro x hx h hh
    exact hbuf x hx h (hh.trans_eq hstep)
  · intro x hx
    have hx' : x ∈ Metric.closedBall a d := Metric.ball_subset_closedBall hx
    have hzero : ‖(0 : Model 4)‖ ≤ d := by
      rw [norm_zero]
      exact hd.le
    have hmem := hbuf x hx' 0 hzero
    rw [add_zero] at hmem
    exact hmem

private theorem limit_at_a_based_endpoint
    {M : Type*} (g : M → SU2) (y : M) (path : ℝ → M)
    (hzero : path 0 = y) (hone : path 1 = y)
    (T : ℕ → ℝ → Matrix2) (H : ℕ → SU2)
    (hend : ∀ n, T n 1 = (H n : Matrix2))
    (f : Matrix2)
    (ht : Tendsto
      (fun n => (g (path 1) : Matrix2) * T n 1 * star (g (path 0) : Matrix2))
      atTop (𝓝 f)) :
    Tendsto (fun n => ((g y * H n * (g y)⁻¹ : SU2) : Matrix2))
      atTop (𝓝 f) := by
  have hid :
      (fun n => (g (path 1) : Matrix2) * T n 1 * star (g (path 0) : Matrix2)) =
      (fun n => ((g y * H n * (g y)⁻¹ : SU2) : Matrix2)) := by
    funext n
    change (g (path 1) : Matrix2) * T n 1 * star (g (path 0) : Matrix2) =
      (g y : Matrix2) * (H n : Matrix2) * star (g y : Matrix2)
    rw [hone, hzero, hend n]
  rw [hid] at ht
  exact ht

private theorem endpoint_control_on_the_inner_ball
    (p : ℝ) (nextStep : Prop) (a : Model 4) (d : ℝ)
    (K : Set (Model 4)) (hK : Metric.ball a d ⊆ K)
    (C : ℝ) (f : Model 4 → Matrix2)
    (hvalue : ∀ x ∈ K, ‖f x‖ ≤ 1)
    (hosc : ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y ^ p)
    (hnext : nextStep →
      (∀ x ∈ Metric.closedBall a d,
        HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
        ∀ h : Model 4, ‖h‖ ≤ d/2 →
          ‖f (x+h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (1+p)) ∧
      ∀ x ∈ Metric.closedBall a d, ∀ y ∈ Metric.closedBall a d,
        ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ p) :
    (∀ x ∈ Metric.ball a d, ‖f x‖ ≤ max 1 C) ∧
    (∀ x ∈ Metric.ball a d, ∀ y ∈ Metric.ball a d,
      ‖f x - f y‖ ≤ max 1 C * dist x y ^ p) ∧
    (nextStep →
      (∀ x ∈ Metric.ball a d,
        HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ max 1 C) ∧
      ∀ x ∈ Metric.ball a d, ∀ y ∈ Metric.ball a d,
        ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ max 1 C * dist x y ^ p) := by
  have hle : C ≤ max 1 C := le_max_right _ _
  have hscale : ∀ x y : Model 4, C * dist x y ^ p ≤ max 1 C * dist x y ^ p := by
    intro x y
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg _)
  have hJ : Metric.ball a d ⊆ Metric.closedBall a d := Metric.ball_subset_closedBall
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (hvalue x (hK hx)).trans (le_max_left _ _)
  · intro x hx y hy
    exact (hosc x (hK hx) y (hK hy)).trans (hscale x y)
  · intro step
    obtain ⟨hD, hdiff⟩ := hnext step
    constructor
    · intro x hx
      obtain ⟨hat, hnorm, _⟩ := hD x (hJ hx)
      exact ⟨hat, hnorm.trans hle⟩
    · intro x hx y hy
      exact (hdiff x (hJ hx) y (hJ hy)).trans (hscale x y)

theorem the_actual_open_plateau_and_ordinary_gauge_equations_give_one_local_atom_bound_prior_to_every_sequence :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let base := extChartAt (𝓡 4) X.baseChart
    ∃ (W : Set (P S)) (θ : P S → ℝ),
      IsOpen W ∧ originalWholeLoopImage S X ⊆ W ∧ W ⊆ complementFrameDomain E X.frameChart ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart θ j)) ∧
      (∀ q ∈ W, θ =ᶠ[𝓝 q] (fun _ => 1)) ∧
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
    (∀ j, IsOpen (O j) ∧ O j ⊆ W) →
    (∀ y ∈ originalWholeLoopImage S X, ∃ j, y ∈ O j) →
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G],
    let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
    ∀ (Ω : Set (Model 4)) (a : Model 4), IsOpen Ω → a ∈ Ω →
    ∀ (q : Model 4 → P S) (v : ∀ x, Fin 2 → TangentSpace (𝓡 4) (q x))
      (J : Model 4 → Matrix2 →L[ℝ] G),
      ContDiffOn ℝ ∞ (fun x => X.ζ (q x)) Ω →
      ContDiffOn ℝ ∞ (fun x => X.η (q x) (v x)) Ω →
      ContDiffOn ℝ ∞ J Ω →
    ∀ (b : Λ), q a ∈ O b → q a ∈ tsupport X.ζ →
    ContDiffOn ℝ ∞ (fun x => base (q x)) Ω →
    ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ (nextStep : Prop) (B : ℝ), 0 ≤ B →
    let control := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (W : Set (Model 4)) (L : ℝ) (f : Model 4 → F) =>
        (∀ x ∈ W, ‖f x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ Metric.closedBall a r ⊆ Ω ∧
    ∀ (w : Λ → Model 4 → H) (g : Λ → P S → SU2)
      (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (T : ℕ → ASDClosedGraph.TwoForm E) (δ : ℕ → ℝ),
    (∀ j, control (V j) B (w j)) →
    (∀ n, fixedPhysicalAtomRead S X (A n) (T n)) →
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    let R := fun (y : P S) (u : TangentSpace (𝓡 4) y) n => cutColumnMatrix E X.frameChart θ (A n) y u
    (∀ j,
      let ψ := (χ j).symm
      let G := fun w => (g j (ψ w) : Matrix2)
      let L := fun z₀ => P₀ j (z₀, w j (Y j z₀))
      ∀ z ∈ D j, DifferentiableAt ℝ G z ∧
      ∀ v : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ∃ M : Matrix2,
          fderiv ℝ G z v = G z * M - L z v * G z ∧
          (∀ m, ‖R (ψ z) u m - M‖ ≤ D₀ j * (∑ j : Fin 4, ‖v j‖) * δ m) ∧
          Tendsto (R (ψ z) u) atTop (𝓝 M) ∧ limUnder atTop (R (ψ z) u) = M) →
      ∃ f : Model 4 → G,
        (∀ x ∈ Metric.ball a r, Tendsto (fun m => J x ((g b (q x) : Matrix2) *
          ASDAdjoint.modelMatrix (U (q x) (T m (q x) (v x))) * ((g b (q x))⁻¹ : SU2)))
          atTop (𝓝 (f x))) ∧
        control (Metric.ball a r) L f := by
  intro Knot disk ν omega S X E base
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  obtain ⟨W, θ, hW, himage, hframe, hcols, hgerm, htransport, hsplit⟩ :=
    the_fixed_plateau_has_the_actual_endpoint_transports_and_finitely_many_smooth_pieces_with_two_sided_joints
      S X
  refine ⟨W, θ, hW, himage, hframe, hcols, hgerm, ?_⟩
  intro Λ H _ _ _ c D V D₀ Y P₀ χ O hdata hO hcover
    G _ _ U Ω a hopen ha q v J hζ hη hJ b hb hsupp hz p hp hp1 nextStep B _hB control
  let I₀ := Icc (0 : ℝ) 1
  let γ := fun (k : Fin X.arity) (z : Model 4) (r : ℝ) => X.Q k (z,r)
  let z : Model 4 → Model 4 := fun x => base (q x)
  let read := fun (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (y : P S) (u : TangentSpace (𝓡 4) y) (n : ℕ) =>
    cutColumnMatrix E X.frameChart θ (A n) y u
  let equations := fun (w : Λ → Model 4 → H) (g : Λ → P S → SU2)
      (A : ℕ → ASDConfiguration.SmoothSU2Connection E) (δ : ℕ → ℝ) =>
    ∀ j,
      let ψ := (χ j).symm
      let G₀ := fun y => (g j (ψ y) : Matrix2)
      let L := fun y => P₀ j (y, w j (Y j y))
      ∀ y ∈ D j, DifferentiableAt ℝ G₀ y ∧
      ∀ h : Model 4,
        let u := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm h)
        ∃ M : Matrix2,
          fderiv ℝ G₀ y h = G₀ y * M - L y h * G₀ y ∧
          (∀ m, ‖read A (ψ y) u m - M‖ ≤ D₀ j * (∑ j : Fin 4, ‖h j‖) * δ m) ∧
          Tendsto (read A (ψ y) u) atTop (𝓝 M) ∧ limUnder atTop (read A (ψ y) u) = M
  let physical := fun (A : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (F : ℕ → Fin X.arity → Model 4 → ℝ → Matrix2) =>
    ∀ m k y, MapsTo (γ k y) I₀ W →
      F m k y 0 = 1 ∧ ∀ r ∈ I₀, F m k y r ∈ SU2 ∧
        HasDerivWithinAt (F m k y)
          (-(read A (γ k y r) (realCurveTangent (𝓡 4) (γ k y) r) m * F m k y r)) I₀ r
  let allowed := fun (g₀ : Model 4 → SU2) (H₀ : ℕ → P S → Fin X.arity → SU2) =>
    ∃ (w : Λ → Model 4 → H) (g : Λ → P S → SU2)
      (A : ℕ → ASDConfiguration.SmoothSU2Connection E) (δ : ℕ → ℝ)
      (F : ℕ → Fin X.arity → Model 4 → ℝ → Matrix2),
      (∀ j, control (V j) B (w j)) ∧
      (∀ m, 0 ≤ δ m) ∧ Tendsto δ atTop (𝓝 0) ∧
      equations w g A δ ∧ physical A F ∧
      (∀ x, g₀ x = g b (q x)) ∧
      (∀ m y k, F m k (base y) 1 = (H₀ m y k : Matrix2))
  have hseq : ∀ k : Fin X.arity, ∃ d : ℝ, 0 < d ∧
      ∀ (g₀ : ℕ → Model 4 → SU2) (H₀ : ℕ → ℕ → P S → Fin X.arity → SU2),
      (∀ n, allowed (g₀ n) (H₀ n)) →
      ∃ C : ℝ, 0 < C ∧ ∀ n, ∃ h : Model 4 → Matrix2,
        (∀ x ∈ Metric.ball a d, X.ζ (q x) ≠ 0 →
          Tendsto (fun m => ((g₀ n x * H₀ n m (q x) k * (g₀ n x)⁻¹ : SU2) : Matrix2))
            atTop (𝓝 (h x))) ∧
        control (Metric.ball a d) C h := by
    intro k
    obtain ⟨N, t, i, d, Z, Ω₀, hd, _, ht0, ht1, ht, hpieces, hjoints,
        hpath, hends, hbuf⟩ :=
      hsplit Λ O hO hcover (q a) hsupp k b hb a Ω z hopen ha hz rfl
    let K := Metric.closedBall a (2*d)
    let path := fun x => γ k (z x)
    have hcompact : IsCompact K := isCompact_closedBall a (2*d)
    have hconvex : Convex ℝ K := convex_closedBall a (2*d)
    obtain ⟨hhalf, hshift, hsmall⟩ := buffered_parameter_sets a d hd K hbuf
    refine ⟨d, hd, ?_⟩
    intro g₀ H₀ hall
    change ∀ n, ∃ (w : Λ → Model 4 → H) (g : Λ → P S → SU2)
      (A : ℕ → ASDConfiguration.SmoothSU2Connection E) (δ : ℕ → ℝ)
      (F : ℕ → Fin X.arity → Model 4 → ℝ → Matrix2),
      (∀ j, control (V j) B (w j)) ∧
      (∀ m, 0 ≤ δ m) ∧ Tendsto δ atTop (𝓝 0) ∧
      equations w g A δ ∧ physical A F ∧
      (∀ x, g₀ n x = g b (q x)) ∧
      (∀ m y l, F m l (base y) 1 = (H₀ n m y l : Matrix2)) at hall
    choose w g A δ F hvalid using hall
    let fields := fun j n => w n j
    have hfields : ∀ j (V₀ : Set (Model 4)), IsCompact V₀ → V₀ ⊆ V j →
        ∀ᶠ L : ℝ in atTop, ∀ n, control V₀ L (fields j n) := by
      intro j V₀ _ hsub
      have hbound : ∀ n, control (V j) B (fields j n) := by
        intro n
        exact (hvalid n).1 j
      exact field_estimates_on_compact_subsets p nextStep (V j) B (fields j)
        hbound V₀ hsub
    obtain ⟨C, hC, hendpoint⟩ :=
      one_physical_subdivision_supplies_the_analytic_bound_for_all_connections_and_the_actual_two_endpoint_actions
        S X θ c D V D₀ Y P₀ hdata p hp hp1 fields nextStep hfields
        K k z b N t i Z Ω₀ hcompact hconvex ht0 ht1 ht hpieces hjoints (d/2) hhalf
    have hpositive : 0 < max 1 C := hC.trans_le (le_max_right _ _)
    refine ⟨max 1 C, hpositive, ?_⟩
    intro n
    obtain ⟨_, hδ, hlim, heq, hphys, hgauge, hF⟩ := hvalid n
    let R := read (A n)
    let curve := fun m x => F n m k (z x)
    have hcurve : ∀ m, ∀ x ∈ K, curve m x 0 = 1 ∧
        ∀ r ∈ I₀, curve m x r ∈ SU2 ∧
          HasDerivWithinAt (curve m x)
            (-(R (path x r) (realCurveTangent (𝓡 4) (path x) r) m * curve m x r)) I₀ r := by
      intro m x hx
      have hm : MapsTo (path x) I₀ W := hpath x hx
      exact hphys m k (z x) hm
    obtain ⟨f, htend, hval, hosc, hnext⟩ :=
      hendpoint (Metric.closedBall a d) hshift n (g n) (A n) (δ n) curve
        hδ hlim hcurve heq
    refine ⟨f, ?_, ?_⟩
    · intro x hx hne
      have hxK := hsmall hx
      have hsupport : q x ∈ tsupport X.ζ := subset_tsupport X.ζ hne
      have hend : path x 0 = q x ∧ path x 1 = q x :=
        hends x hxK (q x) hsupport rfl
      have hlast : ∀ m, curve m x 1 = (H₀ n m (q x) k : Matrix2) := by
        intro m
        exact hF m (q x) k
      rw [hgauge x]
      exact limit_at_a_based_endpoint (g n b) (q x) (path x)
        hend.1 hend.2 (fun m => curve m x) (fun m => H₀ n m (q x) k)
        hlast (f x) (htend x hxK)
    · exact endpoint_control_on_the_inner_ball p nextStep a d K hsmall C f
        hval hosc hnext
  obtain ⟨r, L, hr, hL, hrΩ, hlocal⟩ :=
    a_single_radius_and_bound_control_the_true_weighted_atom_from_sequential_estimates_on_the_finitely_many_loops
      S X Ω a hopen ha q v J hζ hη hJ p hp hp1 nextStep allowed hseq
  refine ⟨r, L, hr, hL, hrΩ, ?_⟩
  intro w g A T δ hw hT hδ hlim R heq
  have hactual : ∀ m, ∃ (H₀ : P S → Fin X.arity → SU2)
      (F : Fin X.arity → Model 4 → ℝ → Matrix2),
      T m = localBodyAtom S X.ζ X.η (fun y => (U y).symm (X.Φ (H₀ y))) ∧
      (∀ y k, F k (base y) 1 = (H₀ y k : Matrix2)) ∧
      ∀ k y, MapsTo (γ k y) I₀ W →
        F k y 0 = 1 ∧ ∀ t ∈ I₀, F k y t ∈ SU2 ∧
          HasDerivWithinAt (F k y)
            (-(R (γ k y t) (realCurveTangent (𝓡 4) (γ k y) t) m * F k y t)) I₀ t := by
    intro m
    exact htransport (A m) (T m) (hT m)
  choose H₀ F hchosen using hactual
  have hbody : ∀ m, T m = localBodyAtom S X.ζ X.η
      (fun y => (U y).symm (X.Φ (H₀ m y))) := by
    intro m
    exact (hchosen m).1
  have hphys : physical A F := by
    intro m k y hmaps
    exact (hchosen m).2.2 k y hmaps
  have heval : ∀ m y k, F m k (base y) 1 = (H₀ m y k : Matrix2) := by
    intro m y k
    exact (hchosen m).2.1 y k
  have hallowed : allowed (fun x => g b (q x)) H₀ :=
    ⟨w, g, A, δ, F, hw, hδ, hlim, heq, hphys, fun _ => rfl, heval⟩
  exact hlocal (fun x => g b (q x)) H₀ T hallowed hbody

end KnotHolonomy.ProofExecution20261113.OriginalEachActualAtomHasOneLocalGaugeUniformLimitBoundBeforeThePerturbedConnectionIsChosen
