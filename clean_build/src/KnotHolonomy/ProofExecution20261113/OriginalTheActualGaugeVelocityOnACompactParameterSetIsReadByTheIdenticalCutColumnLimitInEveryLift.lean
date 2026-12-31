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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeVelocityOnACompactParameterSetIsReadByTheIdenticalCutColumnLimitInEveryLift

universe u

section Pullback

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Bound the weighted sum itself. This also works on the empty compact set,
and does not require any compactness assumption on the unit ball of Y. -/
private theorem bound_direction_on_compact
    (W K : Set Y) (φ : Y → Model 4)
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hφ : ContDiffOn ℝ ∞ φ W) (D₀ : ℝ) (h₀ : Y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ K, D₀ * (∑ j : Fin 4, ‖fderiv ℝ φ y h₀ j‖) ≤ C := by
  let v := fun y => fderiv ℝ φ y h₀
  have hdf : ContinuousOn (fderiv ℝ φ) W :=
    hφ.continuousOn_fderiv_of_isOpen hW (by simp)
  have hv : ContinuousOn v K :=
    (hdf.mono hKW).clm_apply continuousOn_const
  have hcomponent : ∀ j : Fin 4, ContinuousOn (fun y => ‖v y j‖) K := by
    intro j
    let coord : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj j
    have hp : ContinuousOn (coord ∘ v) K := coord.continuous.comp_continuousOn hv
    exact hp.norm
  let cost := fun y => D₀ * (∑ j : Fin 4, ‖v y j‖)
  have hcost : ContinuousOn cost K := by
    apply continuousOn_const.mul
    exact continuousOn_finsetSum _ fun j _ => hcomponent j
  obtain ⟨B, hB⟩ := hK.bddAbove_image hcost
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro y hy
  have hval : cost y ≤ B := hB ⟨y, hy, rfl⟩
  exact hval.trans (le_max_right _ _)

/-- Pull the ordinary matrix differential back using only equality near y.
This step needs differentiability of the coordinate reading at one point. -/
private theorem matrix_derivative_on_germ
    (F : Y → Matrix2) (G : Model 4 → Matrix2) (φ : Y → Model 4)
    (y : Y) (he : F =ᶠ[𝓝 y] G ∘ φ)
    (hG : DifferentiableAt ℝ G (φ y)) (hφ : DifferentiableAt ℝ φ y) :
    DifferentiableAt ℝ F y ∧
    F y = G (φ y) ∧
    ∀ h : Y, fderiv ℝ F y h = fderiv ℝ G (φ y) (fderiv ℝ φ y h) := by
  let T := (fderiv ℝ G (φ y)).comp (fderiv ℝ φ y)
  have hcomp : HasFDerivAt (G ∘ φ) T y :=
    hG.hasFDerivAt.comp y hφ.hasFDerivAt
  have hF : HasFDerivAt F T y := hcomp.congr_of_eventuallyEq he
  refine ⟨hF.differentiableAt, he.eq_of_nhds, ?_⟩
  intro h
  rw [hF.fderiv]
  rfl

variable {N : Type u} [TopologicalSpace N] [ChartedSpace (Model 4) N]

/-- The point and the vector are arguments of the same dependent function.
Eliminating the point equality first turns the canonical cast into the identity. -/
private theorem transport_reading
    (R : (p : N) → TangentSpace (𝓡 4) p → ℕ → Matrix2)
    (p q : N) (hpq : p = q)
    (u : TangentSpace (𝓡 4) p) (v : TangentSpace (𝓡 4) q)
    (hu : u = tangentSpaceCast (𝓡 4) q p v) :
    R p u = R q v := by
  subst p
  change u = v at hu
  exact congrArg (R q) hu

/-- Apply the germ identity and the chain rule to precisely the velocity used
in the column sequence. There is no choice of a representative of a limit. -/
private theorem reading_of_composite_velocity
    (R : (p : N) → TangentSpace (𝓡 4) p → ℕ → Matrix2)
    (γ : Y → N) (ψ : Model 4 → N) (φ : Y → Model 4)
    (y : Y) (he : γ =ᶠ[𝓝 y] ψ ∘ φ)
    (hψ : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) ψ (φ y))
    (hφ : DifferentiableAt ℝ φ y) (h : Y) :
    let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm h
    let v := fderiv ℝ φ y h
    let t := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ y)).symm v
    R (γ y) (mfderiv 𝓘(ℝ, Y) (𝓡 4) γ y w) =
      R (ψ (φ y)) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ (φ y) t) := by
  intro w v t
  have hchart :
      mfderiv 𝓘(ℝ, Y) 𝓘(ℝ, Model 4) φ y w = t := by
    dsimp only [w, t, v]
    rw [mfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hchain :
      mfderiv 𝓘(ℝ, Y) (𝓡 4) (ψ ∘ φ) y w =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ (φ y) t := by
    rw [mfderiv_comp y hψ hφ.mdifferentiableAt]
    exact congrArg (fun b => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ (φ y) b) hchart
  have hgerm := he.mfderiv_eq (I := 𝓘(ℝ, Y)) (I' := 𝓡 4)
  have hvector :
      mfderiv 𝓘(ℝ, Y) (𝓡 4) γ y w =
      tangentSpaceCast (𝓡 4) (ψ (φ y)) (γ y)
        (mfderiv 𝓘(ℝ, Y) (𝓡 4) (ψ ∘ φ) y w) :=
    congrArg (fun op => op w) hgerm
  rw [hchain] at hvector
  exact transport_reading R (γ y) (ψ (φ y)) he.eq_of_nhds _ _ hvector

variable [IsManifold (𝓡 4) ∞ N]

/-- The open parameter set supplies a germ even at a boundary point of K.
The inverse is differentiated on the open coordinate domain D. -/
private theorem parameter_in_chart
    (a : N) (D : Set (Model 4)) (W : Set Y) (γ : Y → N) :
    let χ := extChartAt (𝓡 4) a
    let φ := χ ∘ γ
    IsOpen D → D ⊆ χ.target → IsOpen W →
    ContMDiffOn 𝓘(ℝ, Y) (𝓡 4) ∞ γ W →
    MapsTo γ W (χ.source ∩ χ ⁻¹' D) →
    ContDiffOn ℝ ∞ φ W ∧ MapsTo φ W D ∧
    ∀ y ∈ W, γ =ᶠ[𝓝 y] χ.symm ∘ φ ∧
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) χ.symm (φ y) := by
  intro χ φ hD htarget hW hγ hmaps
  have hsource : MapsTo γ W χ.source := fun _ hy => (hmaps hy).1
  have hφD : MapsTo φ W D := fun _ hy => (hmaps hy).2
  have hc : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := a))
  have hφ : ContDiffOn ℝ ∞ φ W := (hc.comp hγ hsource).contDiffOn
  refine ⟨hφ, hφD, ?_⟩
  intro y hy
  have he : γ =ᶠ[𝓝 y] χ.symm ∘ φ := by
    filter_upwards [hW.mem_nhds hy] with x hx
    exact (χ.left_inv (hsource hx)).symm
  have hinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ χ.symm D :=
    (contMDiffOn_extChartAt_symm a).mono htarget
  have hat := hinv.contMDiffAt (hD.mem_nhds (hφD hy))
  exact ⟨he, hat.mdifferentiableAt (by simp)⟩

end Pullback

theorem the_common_physical_gauge_equation_pulls_back_to_any_smooth_parameter_with_its_actual_velocity_limit :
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
    ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    ∀ (W K : Set Y) (γ : Y → P S),
    let φ := χ ∘ γ
    IsOpen W → IsCompact K → K ⊆ W →
    ContMDiffOn 𝓘(ℝ, Y) (𝓡 4) ∞ γ W → MapsTo γ W O →
    ContDiffOn ℝ ∞ φ W ∧ MapsTo φ W D ∧
    ∀ h₀ : Y, ∃ C : ℝ, 0 ≤ C ∧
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
    let F := fun y => (g (γ y) : Matrix2)
    ∀ y ∈ K, DifferentiableAt ℝ F y ∧ ∀ h : Y,
      let u := mfderiv 𝓘(ℝ, Y) (𝓡 4) γ y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm h)
      let M := limUnder atTop (R (γ y) u)
      fderiv ℝ F y h = F y * M - L (φ y) (fderiv ℝ φ y h) * F y ∧
      Tendsto (R (γ y) u) atTop (𝓝 M) ∧
      (h = h₀ → ∀ m, ‖R (γ y) u m - M‖ ≤ C * δ m) := by
  intro Knot disk ν omega S X θ E a D D₀ χ ψ O
    hD htarget _hD₀ Y instY instSpace W K γ φ hW hK hKW hγ hmaps
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨hφ, hφD, hlocal⟩ :=
    parameter_in_chart a D W γ hD htarget hW hγ hmaps
  refine ⟨hφ, hφD, ?_⟩
  intro h₀
  obtain ⟨C, hC, hcost⟩ :=
    bound_direction_on_compact W K φ hW hK hKW hφ D₀ h₀
  refine ⟨C, hC, ?_⟩
  intro g A δ L G R hδ hread F y hy
  have hyW := hKW hy
  have hdφ : DifferentiableAt ℝ φ y :=
    (hφ.contDiffAt (hW.mem_nhds hyW)).differentiableAt (by simp)
  obtain ⟨he, hψ⟩ := hlocal y hyW
  obtain ⟨hG, hdir⟩ := hread (φ y) (hφD hyW)
  have hmatrix : F =ᶠ[𝓝 y] G ∘ φ := by
    filter_upwards [he] with x hx
    exact congrArg (fun p => (g p : Matrix2)) hx
  obtain ⟨hdF, hvalue, hderiv⟩ :=
    matrix_derivative_on_germ F G φ y hmatrix hG hdφ
  refine ⟨hdF, ?_⟩
  intro h u M
  let v := fderiv ℝ φ y h
  let t := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ y)).symm v
  let w := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ψ (φ y) t
  have hR : R (γ y) u = R (ψ (φ y)) w :=
    reading_of_composite_velocity R γ ψ φ y he hψ hdφ h
  obtain ⟨B, heq, herr, hlim, hcanonical⟩ := hdir v
  have hM : M = B := by
    change limUnder atTop (R (γ y) u) = B
    rw [hR]
    exact hcanonical
  refine ⟨?_, ?_, ?_⟩
  · calc
      fderiv ℝ F y h = fderiv ℝ G (φ y) v := hderiv h
      _ = G (φ y) * B - L (φ y) v * G (φ y) := heq
      _ = F y * M - L (φ y) v * F y := by rw [hvalue, hM]
  · rw [hM, hR]
    exact hlim
  · intro hh m
    have hweight : D₀ * (∑ j : Fin 4, ‖v j‖) ≤ C := by
      change D₀ * (∑ j : Fin 4, ‖fderiv ℝ φ y h j‖) ≤ C
      rw [hh]
      exact hcost y hy
    rw [hM, hR]
    exact (herr m).trans (mul_le_mul_of_nonneg_right hweight (hδ m))

end KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeVelocityOnACompactParameterSetIsReadByTheIdenticalCutColumnLimitInEveryLift
