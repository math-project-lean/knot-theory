import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open private orientation_eval_chart_coordinates orientation_chartFrameAt_eq
  modelBasisDet_contDiff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrientationAlongSmoothMaps

/-- The original smooth orientation can be evaluated along an arbitrary
smooth source model, including the actual three-dimensional boundary times
an open real interval. The same native chart formula and top form are used. -/
theorem same_physical_orientation_is_smooth_along_the_given_native_vectors
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M]
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace X] [ChartedSpace H X]
    (O : SmoothOrientation (n := n) M) (s : X → M) (x₀ : X)
    (u : ∀ x, Fin n → TangentSpace (𝓡 n) (s x))
    (hs : ContMDiffAt I (𝓡 n) ∞ s x₀)
    (hu : ∀ i, ContMDiffAt I (𝓡 n).tangent ∞
      (fun x => (⟨s x,u x i⟩ : TangentBundle (𝓡 n) M)) x₀) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun x => O.topForm (s x) (u x)) x₀ := by
  let a := s x₀
  let tr := trivializationAt (Model n) (TangentSpace (𝓡 n) (M := M)) a
  let c : Model n → ℝ := fun z =>
    O.topForm ((extChartAt (𝓡 n) a).symm z) (chartFrame a z)
  have hAt : (extChartAt (𝓡 n) a) a ∈ (extChartAt (𝓡 n) a).target :=
    (extChartAt (𝓡 n) a).map_source (mem_extChartAt_source a)
  have hc : ContDiffAt ℝ ∞ c ((extChartAt (𝓡 n) a) a) :=
    (O.coefficients_smooth a).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hAt)
  have hChart : ContMDiffAt I (𝓡 n) ∞
      (fun x => (extChartAt (𝓡 n) a) (s x)) x₀ :=
    contMDiffAt_extChartAt.comp x₀ hs
  have hCoeff : ContMDiffAt I 𝓘(ℝ,ℝ) ∞
      (fun x => c ((extChartAt (𝓡 n) a) (s x))) x₀ :=
    hc.contMDiffAt.comp x₀ hChart
  have hCoordinates (i : Fin n) : ContMDiffAt I (𝓡 n) ∞
      (fun x => (tr (⟨s x,u x i⟩ : TangentBundle (𝓡 n) M)).2) x₀ :=
    (Bundle.contMDiffAt_totalSpace (IB := 𝓡 n)
      (F := Model n) (E := TangentSpace (𝓡 n))).mp (hu i) |>.2
  have hDet : ContMDiffAt I 𝓘(ℝ,ℝ) ∞
      (fun x => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        (fun i => (tr (⟨s x,u x i⟩ : TangentBundle (𝓡 n) M)).2)) x₀ :=
    (modelBasisDet_contDiff n).contDiffAt.contMDiffAt.comp x₀
      (contMDiffAt_pi_space.mpr hCoordinates)
  apply (hCoeff.mul hDet).congr_of_eventuallyEq
  have hNear : ∀ᶠ x in 𝓝 x₀, s x ∈ (extChartAt (𝓡 n) a).source :=
    hs.continuousAt ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  filter_upwards [hNear] with x hx
  rw [orientation_eval_chart_coordinates O a (s x) hx (u x),
    orientation_chartFrameAt_eq O a (s x) hx]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrientationAlongSmoothMaps
