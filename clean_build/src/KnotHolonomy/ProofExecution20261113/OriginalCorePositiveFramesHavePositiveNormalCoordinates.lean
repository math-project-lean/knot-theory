import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionOrientedNormalFrame CompletionInducedNormalArea

namespace KnotHolonomy.ProofExecution20261113.OriginalCorePositiveFramesHavePositiveNormalCoordinates

private theorem positive_columns {E : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ x y, A x y = -A y x)
    (e f : E) (hf : 0 < A e f) (u v : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < A (u 0 • e + u 1 • f) (v 0 • e + v 1 • f)) :
    0 < (!![u 0,v 0; u 1,v 1] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  have h0 : A e e = 0 := by linarith [ha e e]
  have h1 : A f f = 0 := by linarith [ha f f]
  have he : A (u 0 • e + u 1 • f) (v 0 • e + v 1 • f) =
      (!![u 0,v 0; u 1,v 1] : Matrix (Fin 2) (Fin 2) ℝ).det * A e f := by
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, h0, h1, ha f e,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [he] at hpos
  exact pos_of_mul_pos_left hpos hf.le

private theorem complex_columns (B : ℂ →L[ℝ] ℂ) (u v : EuclideanSpace ℝ (Fin 2))
    (h0 : B 1 = Complex.orthonormalBasisOneI.repr.symm u)
    (h1 : B Complex.I = Complex.orthonormalBasisOneI.repr.symm v) :
    B.det = (!![u 0,v 0; u 1,v 1] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    h0, h1, Complex.orthonormalBasisOneI_repr_symm_apply]

theorem the_same_positive_core_frames_have_positive_normal_coordinates :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (t : Fin 2 → TangentSpace (𝓡∂ 2) p)
      (n₀ n₁ : TangentSpace (𝓡∂ 4) (globalProperTransform d p)),
    let D := mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p
    Completion.PositiveSourceFrame d p t →
    Completion.PositiveAmbientFrame d (globalProperTransform d p)
      ![D (t 0), D (t 1), n₀, n₁] →
    let a := Completion.surfaceCore d p
    let U := fun n : TangentSpace (𝓡∂ 4) (globalProperTransform d p) =>
      normalCoordinates d a a (coreNormalTransport d p ((compactTangentImage d p).mkQ n))
    let u := U n₀
    let v := U n₁
    0 < (!![u 0,v 0; u 1,v 1] : Matrix (Fin 2) (Fin 2) ℝ).det ∧
    ∀ B : ℂ →L[ℝ] ℂ, B 1 = Complex.orthonormalBasisOneI.repr.symm u →
      B Complex.I = Complex.orthonormalBasisOneI.repr.symm v → 0 < B.det := by
  intro K d p
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro t n₀ n₁ ht hn
  let D := mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p
  let a := Completion.surfaceCore d p
  let S := mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
  let t' := fun i => S (t i)
  let D' := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) a
  let A := coreAmbientDerivative d p
  have hs : (Completion.surfaceMap d) ∘ (Completion.surfaceCore d) =
      (Completion.ambientCore d) ∘ (globalProperTransform d) := by
    funext x
    exact Completion.surfaceMap_core d x
  have h1 := mfderiv_comp p
    ((G.surfaceEmbedding.contMDiff (Completion.surfaceCore d p)).mdifferentiableAt (by simp))
    ((G.surfaceCore_smooth p).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp p
    ((G.ambientCore_smooth (globalProperTransform d p)).mdifferentiableAt (by simp))
    (((globalProperTransform_isSmoothEmbedding d).contMDiff p).mdifferentiableAt (by simp))
  rw [hs] at h1
  have he (x : TangentSpace (𝓡∂ 2) p) : A (D x) = D' (S x) :=
    congrArg (fun f => f x) (h2.symm.trans h1)
  have ht' : 0 < G.surfaceOrientation.topForm a t' := G.surfaceOrientation_core p t ht
  have hn' : 0 < G.ambientOrientation.topForm (Completion.surfaceMap d a)
      ![D' (t' 0), D' (t' 1), A n₀, A n₁] := by
    let F : Fin 4 → TangentSpace (𝓡∂ 4) (globalProperTransform d p) :=
      ![D (t 0), D (t 1), n₀, n₁]
    have hF : (fun i => A (F i)) =
        (![D' (t' 0), D' (t' 1), A n₀, A n₁] :
          Fin 4 → TangentSpace (𝓡 4) (Completion.surfaceMap d a)) := by
      funext i
      fin_cases i
      · exact he (t 0)
      · exact he (t 1)
      · rfl
      · rfl
    rw [← hF]
    exact G.ambientOrientation_core (globalProperTransform d p) F hn
  let q₀ := coreNormalTransport d p ((compactTangentImage d p).mkQ n₀)
  let q₁ := coreNormalTransport d p ((compactTangentImage d p).mkQ n₁)
  have hpos : 0 < normalArea d a q₀ q₁ := by
    rw [normalArea_lift_formula d a t' ht'.ne' q₀ q₁ (A n₀) (A n₁)
      (coreNormalTransport_mkQ d p n₀).symm (coreNormalTransport_mkQ d p n₁).symm]
    exact div_pos hn' ht'
  have ha := CompletionNormalQuotientLocalFactory.localBaseSet_self d a
  have hf := ((orientedNormalFrame_spec d a).2.2 a ha).2.2.1
  have hrec := (normalCoordinates_spec d a a ha).2.1
  let u := normalCoordinates d a a q₀
  let v := normalCoordinates d a a q₁
  have expand (z : Model 2) :
      normalVector d a a z =
        z 0 • orientedNormalFrame d a 0 a + z 1 • orientedNormalFrame d a 1 a := by
    change innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0) z •
        orientedNormalFrame d a 0 a +
      innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1) z •
        orientedNormalFrame d a 1 a = _
    simp [innerSL_apply_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hu := (hrec q₀).symm.trans (expand u)
  have hv := (hrec q₁).symm.trans (expand v)
  rw [hu, hv] at hpos
  have hd := positive_columns (normalArea d a) (normalArea_alternating d a)
    _ _ hf u v hpos
  refine ⟨hd, ?_⟩
  intro B hb hc
  rw [complex_columns B u v hb hc]
  exact hd

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (t : Fin 2 → TangentSpace (𝓡∂ 2) p)
      (n₀ n₁ : TangentSpace (𝓡∂ 4) (globalProperTransform d p)),
    let D := mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p
    Completion.PositiveSourceFrame d p t →
    Completion.PositiveAmbientFrame d (globalProperTransform d p)
      ![D (t 0), D (t 1), n₀, n₁] →
    let a := Completion.surfaceCore d p
    let U := fun n : TangentSpace (𝓡∂ 4) (globalProperTransform d p) =>
      normalCoordinates d a a (coreNormalTransport d p ((compactTangentImage d p).mkQ n))
    let u := U n₀
    let v := U n₁
    0 < (!![u 0,v 0; u 1,v 1] : Matrix (Fin 2) (Fin 2) ℝ).det ∧
    ∀ B : ℂ →L[ℝ] ℂ, B 1 = Complex.orthonormalBasisOneI.repr.symm u →
      B Complex.I = Complex.orthonormalBasisOneI.repr.symm v → 0 < B.det := the_same_positive_core_frames_have_positive_normal_coordinates

end KnotHolonomy.ProofExecution20261113.OriginalCorePositiveFramesHavePositiveNormalCoordinates
