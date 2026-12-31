import KnotHolonomy.ProofExecution20261113.CompletionInducedNormalAreaCore
import KnotHolonomy.ProofExecution20261113.CompletionNativeNormalOrientation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.CompletionInducedNormalArea
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

private theorem continuousTopForm_basis_ne_zero {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (e : Basis (Fin n) ℝ V)
    (f : V [⋀^Fin n]→L[ℝ] ℝ) (hf : f ≠ 0) : f e ≠ 0 := by
  have h : f.toAlternatingMap ≠ 0 := by
    intro hz
    apply hf
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    simpa using hz
  exact (AlternatingMap.map_basis_ne_zero_iff e f.toAlternatingMap).2 h

private theorem selected_surface_topForm_ne_zero : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ p : Completion.Surface d, G.surfaceOrientation.topForm p (surfaceTangentFrame d p) ≠ 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p
  let C := surfaceTangentCoordinates d p
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map C.symm.toLinearEquiv
  have hb := continuousTopForm_basis_ne_zero b (G.surfaceOrientation.topForm p)
    (G.surfaceOrientation.nonvanishing p)
  simpa [surfaceTangentFrame, b, C, Module.Basis.coe_map, Function.comp_def] using hb

private theorem exists_positive_surface_frame : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ p : Completion.Surface d, ∃ t : Fin 2 → TangentSpace (𝓡 2) p,
      0 < G.surfaceOrientation.topForm p t := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p
  let t := surfaceTangentFrame d p
  have ht : G.surfaceOrientation.topForm p t ≠ 0 := selected_surface_topForm_ne_zero d p
  by_cases hp : 0 < G.surfaceOrientation.topForm p t
  · exact ⟨t, hp⟩
  · refine ⟨![-t 0, t 1], ?_⟩
    let F := (G.surfaceOrientation.topForm p).toAlternatingMap
    have hv : (![t 0, t 1] : Fin 2 → TangentSpace (𝓡 2) p) = t := by
      funext i
      fin_cases i <;> rfl
    have he' : F ![-t 0, t 1] = -F ![t 0, t 1] := by
      change F.curryLeft (-t 0) ![t 1] = -F.curryLeft (t 0) ![t 1]
      simp only [map_neg, AlternatingMap.neg_apply]
    have he : G.surfaceOrientation.topForm p ![-t 0, t 1] =
        -G.surfaceOrientation.topForm p t := by
      change G.surfaceOrientation.topForm p ![-t 0, t 1] =
        -G.surfaceOrientation.topForm p ![t 0, t 1] at he'
      rw [hv] at he'
      exact he'
    rw [he]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) ht)

run_cmd do let e ← IO.getStderr; e.putStrLn "B164:NATIVE_POSITIVE_START:NOT_PASS"; e.flush

theorem normalArea_native_positive :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (side : Bool) (p : Circle × Completion.PositiveTime),
0 < normalArea d (CompletionNativeEndNormalMetric.endSurface d side p)
 (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
 (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  let s := CompletionNativeEndNormalMetric.endSurface d side p
  let N := CompletionNativeEndNormalMetric.endNormalAmbient d side p
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let q0 := CompletionNativeEndNormalMetric.endNormalFrame d side p (b 0)
  let q1 := CompletionNativeEndNormalMetric.endNormalFrame d side p (b 1)
  obtain ⟨t, ht⟩ := exists_positive_surface_frame d s
  have hn0 : (CompletionNormalQuotientTransport.completedTangentImage d s).mkQ (N (b 0)) = q0 := by
    simp [q0, N, s, CompletionNativeEndNormalMetric.endNormalFrame_apply,
      CompletionNativeEndNormalMetric.endNormalLift]
  have hn1 : (CompletionNormalQuotientTransport.completedTangentImage d s).mkQ (N (b 1)) = q1 := by
    simp [q1, N, s, CompletionNativeEndNormalMetric.endNormalFrame_apply,
      CompletionNativeEndNormalMetric.endNormalLift]
  have hp := CompletionNativeNormalOrientation.nativeEnd_frame_positive d side p t ht
  have hf := normalArea_lift_formula d s t (ne_of_gt ht) q0 q1 (N (b 0)) (N (b 1)) hn0 hn1
  rw [hf]
  exact div_pos hp ht

run_cmd do let e ← IO.getStderr; e.putStrLn "B164:DRAFT_PARTIAL_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionInducedNormalArea
