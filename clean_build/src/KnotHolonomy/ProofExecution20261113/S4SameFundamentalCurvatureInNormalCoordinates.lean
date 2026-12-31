import KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCoordinateCurvature
import KnotHolonomy.ProofExecution20261113.S4OriginalFundamentalCurvatureNormalCliffordContraction

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4SameFundamentalCurvatureInNormalCoordinates

universe u

private def recordBoundary (stage : String) : IO Unit := do
  IO.eprintln s!"B714:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev NativeSmoothField :=
  ContMDiffSection (𝓡 4) E4 ∞ (TangentSpace (𝓡 4) : S4 → Type)

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private theorem pullback_cartan
    (Γ : (q : S4) → TangentSpace (𝓡 4) q → Mat2)
    (U : Set S4) (hU : IsOpen U)
    (hΓ : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,Mat2) ∞
      (fun t : TangentBundle (𝓡 4) S4 => Γ t.proj t.snd)
      ((fun t : TangentBundle (𝓡 4) S4 => t.proj) ⁻¹' U))
    (hZero : ∀ q : S4, Γ q 0 = 0) :
  ∀ (B : Set E4), IsOpen B →
  ∀ (N : E4 → S4), ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ N B →
  Set.MapsTo N B U →
  let col := fun (i : Fin 4) (x : E4) =>
    mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (S4StereographicMetric.basis i);
  ∀ (W : Fin 4 → NativeSmoothField),
    (∀ x ∈ B, ∀ i, W i (N x) = col i x) →
    (∀ x ∈ B, ∀ i j,
      _root_.VectorField.mlieBracket (𝓡 4) (fun q : S4 => W i q) (fun q : S4 => W j q) (N x) = 0) →
  let γW := fun (i : Fin 4) (q : S4) =>
    Γ q (W i q);
  let γN := fun (i : Fin 4) (x : E4) =>
    Γ (N x) (col i x);
  let d := fun (i j : Fin 4) (x : E4) => fderiv ℝ (γN j) x (S4StereographicMetric.basis i);
  (∀ i, ContDiffOn ℝ ∞ (γN i) B) ∧
  ∀ x ∈ B, ∀ i j : Fin 4,
    d i j x = mvfderiv (𝓡 4) (γW j) (N x) (W i (N x)) ∧
    (mvfderiv (𝓡 4) (γW j) (N x) (W i (N x)) -
      mvfderiv (𝓡 4) (γW i) (N x) (W j (N x)) -
      Γ (N x)
        (_root_.VectorField.mlieBracket (𝓡 4) (fun q : S4 => W i q) (fun q : S4 => W j q) (N x)) +
      γW i (N x) * γW j (N x) - γW j (N x) * γW i (N x)) =
      d i j x - d j i x + γN i x * γN j x - γN j x * γN i x := by
  intro B hB N hN hMaps col W hW hBracket γW γN d
  let lift (i : Fin 4) (q : S4) : TangentBundle (𝓡 4) S4 := ⟨q, W i q⟩
  have hField (i : Fin 4) : ContMDiffOn (𝓡 4) 𝓘(ℝ,Mat2) ∞ (γW i) U := by
    have hLift : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (lift i) U :=
      (W i).contMDiff.contMDiffOn
    have hLiftMaps :
        MapsTo (lift i) U ((fun t : TangentBundle (𝓡 4) S4 => t.proj) ⁻¹' U) :=
      fun _ hq => hq
    exact hΓ.comp hLift hLiftMaps
  have hSame (i : Fin 4) : EqOn (γN i) (γW i ∘ N) B := by
    intro x hx
    change Γ (N x) (col i x) = Γ (N x) (W i (N x))
    rw [hW x hx i]
  have hSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (γN i) B :=
    ((hField i).comp hN hMaps).contDiffOn.congr (hSame i)
  have hDeriv (x : E4) (hx : x ∈ B) (i j : Fin 4) :
      d i j x = mvfderiv (𝓡 4) (γW j) (N x) (W i (N x)) := by
    have hgerm : γN j =ᶠ[𝓝 x] (γW j ∘ N) := by
      filter_upwards [hB.mem_nhds hx] with z hz
      exact hSame j hz
    have hDgerm : fderiv ℝ (γN j) x = fderiv ℝ (γW j ∘ N) x := hgerm.fderiv_eq
    have hWN : N x ∈ U := hMaps hx
    have hWdiff : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Mat2) (γW j) (N x) :=
      ((hField j (N x) hWN).contMDiffAt (hU.mem_nhds hWN)).mdifferentiableAt (by simp)
    have hNdiff : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) N x :=
      ((hN x hx).contMDiffAt (hB.mem_nhds hx)).mdifferentiableAt (by simp)
    have hChain :=
      mvfderiv_comp_apply (I := 𝓘(ℝ,E4)) (I' := (𝓡 4)) x hWdiff hNdiff
        (S4StereographicMetric.basis i)
    rw [mvfderiv_eq_fderiv] at hChain
    change fderiv ℝ (γW j ∘ N) x (S4StereographicMetric.basis i) =
      mvfderiv (𝓡 4) (γW j) (N x) (col i x) at hChain
    change fderiv ℝ (γN j) x (S4StereographicMetric.basis i) = _
    rw [hDgerm, hW x hx i]
    exact hChain
  refine ⟨hSmooth, ?_⟩
  intro x hx i j
  refine ⟨hDeriv x hx i j, ?_⟩
  have hi : γW i (N x) = γN i x := (hSame i hx).symm
  have hj : γW j (N x) = γN j x := (hSame j hx).symm
  rw [← hDeriv x hx i j, ← hDeriv x hx j i, hBracket x hx i j, hZero, sub_zero, hi, hj]

run_cmd recordBoundary "SAME_NORMAL_FIELD_GERMS_AND_CARTAN"

private theorem fundamentalGamma_zero
    (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (a q : S4) :
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a q 0 = 0 := by
  apply Matrix.ext
  intro i j
  simp only [S4FundamentalConnectionCoordinates.fundamentalGamma, map_zero,
    PiLp.zero_apply, Matrix.zero_apply]

theorem the_original_fundamental_cartan_curvature_pulls_back_in_the_actual_normal_fields :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  ∀ (a : S4) (B : Set E4), IsOpen B →
  ∀ (N : E4 → S4), ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ N B →
  Set.MapsTo N B (S4LocalTwistedCharts.fundamentalChart E a).baseSet →
  let col := fun (i : Fin 4) (x : E4) =>
    mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (S4StereographicMetric.basis i);
  ∀ (W : Fin 4 → S4NativeGlobalCurvature.SmoothField),
    (∀ x ∈ B, ∀ i, W i (N x) = col i x) →
    (∀ x ∈ B, ∀ i j,
      _root_.VectorField.mlieBracket (𝓡 4) (fun q : S4 => W i q) (fun q : S4 => W j q) (N x) = 0) →
  let γW := fun (i : Fin 4) (q : S4) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (W i q);
  let γN := fun (i : Fin 4) (x : E4) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (N x) (col i x);
  let d := fun (i j : Fin 4) (x : E4) => fderiv ℝ (γN j) x (S4StereographicMetric.basis i);
  (∀ i, ContDiffOn ℝ ∞ (γN i) B) ∧
  ∀ x ∈ B, ∀ i j : Fin 4,
    d i j x = mvfderiv (𝓡 4) (γW j) (N x) (W i (N x)) ∧
    (mvfderiv (𝓡 4) (γW j) (N x) (W i (N x)) -
      mvfderiv (𝓡 4) (γW i) (N x) (W j (N x)) -
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a (N x)
        (_root_.VectorField.mlieBracket (𝓡 4) (fun q : S4 => W i q) (fun q : S4 => W j q) (N x)) +
      γW i (N x) * γW j (N x) - γW j (N x) * γW i (N x)) =
      d i j x - d j i x + γN i x * γN j x - γN j x * γN i x := by
  intro E A hA a
  let chart := S4LocalTwistedCharts.fundamentalChart E a
  exact pullback_cartan (S4FundamentalConnectionCoordinates.fundamentalGamma E A a)
    chart.baseSet chart.open_baseSet
    (S4FundamentalConnectionCoordinates.fundamental_gamma_smooth E A hA a)
    (fundamentalGamma_zero E A a)

run_cmd recordBoundary "ACTUAL_FUNDAMENTAL_CHART_AND_CONNECTION"

end KnotHolonomy.ProofExecution20261113.S4SameFundamentalCurvatureInNormalCoordinates
