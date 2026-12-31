import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
Coordinate transport for the action of the Lie bracket on a smooth map.
Draft: this file has not been elaborated or checked by Lean.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Module
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix

namespace KnotHolonomy.ProofExecution20261113.ModelFourLieBracketDifferentiation

universe u v

run_cmd do let err ← IO.getStderr; err.putStrLn "B69_BOUNDARY:BEGIN:NOT_PASS"; err.flush

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual pullback field in the chart centered at `q`. -/
private def chartField (q : M) (V : ∀ x : M, TangentSpace (𝓡 4) x) : Model 4 → Model 4 :=
  VectorField.mpullbackWithin 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) q).symm V
    (Set.range (𝓡 4))

/-- First derivatives agree on an actual neighborhood in the fixed chart. -/
private theorem directional_chart_germ (f : M → F)
    (V : ∀ x : M, TangentSpace (𝓡 4) x) (q : M)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞ f q) :
    (fun y : Model 4 => mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) q).symm y)
      (V ((extChartAt (𝓡 4) q).symm y))) =ᶠ[𝓝 (extChartAt (𝓡 4) q q)]
    (fun y : Model 4 => fderiv ℝ (f ∘ (extChartAt (𝓡 4) q).symm) y
      (chartField q V y)) := by
  let φ := extChartAt (𝓡 4) q
  have hfinite : ContMDiffAt (𝓡 4) 𝓘(ℝ, F) 1 f q := hf.of_le (by simp)
  have hnear : ∀ᶠ p in 𝓝 q, MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) f p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (I := 𝓡 4)
      (I' := 𝓘(ℝ, F)) (n := 1) (by simp)).mp hfinite
    filter_upwards [h] with p hp
    exact hp.mdifferentiableAt one_ne_zero
  have hinv : Tendsto φ.symm (𝓝 (φ q)) (𝓝 q) := by
    simpa [φ] using (continuousAt_extChartAt_symm (I := 𝓡 4) q).tendsto
  have htarget : φ.target ∈ 𝓝 (φ q) := by
    simpa [φ] using (extChartAt_target_mem_nhds (I := 𝓡 4) q)
  filter_upwards [htarget, hinv.eventually hnear] with y hy hfy
  have hsymm : MDifferentiableWithinAt 𝓘(ℝ, Model 4) (𝓡 4)
      φ.symm (Set.range (𝓡 4)) y := by
    exact mdifferentiableWithinAt_extChartAt_symm hy
  have hunique : UniqueMDiffWithinAt 𝓘(ℝ, Model 4) (Set.range (𝓡 4)) y := by
    rw [(𝓡 4).range_eq_univ]
    exact uniqueMDiffWithinAt_univ 𝓘(ℝ, Model 4)
  have hchain := mvfderiv_comp_mfderivWithin (I := 𝓡 4)
    (I' := 𝓘(ℝ, Model 4)) y hfy hsymm hunique
  have hinvertible := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) hy
  have hcancel :
      (mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) φ.symm (Set.range (𝓡 4)) y)
        ((mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) φ.symm (Set.range (𝓡 4)) y).inverse
          (V (φ.symm y))) = V (φ.symm y) := by
    exact (hinvertible.inverse_apply_eq.mp rfl).symm
  have happly := congrArg
    (fun L => L ((mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) φ.symm
      (Set.range (𝓡 4)) y).inverse (V (φ.symm y)))) hchain
  simp only [ContinuousLinearMap.comp_apply, hcancel] at happly
  rw [(𝓡 4).range_eq_univ, mvfderivWithin_univ, mvfderiv_eq_fderiv] at happly
  simpa [chartField, VectorField.mpullbackWithin_apply, φ,
    NormedSpace.fromTangentSpace, tangentSpaceCastModel] using happly.symm


run_cmd do let err ← IO.getStderr; err.putStrLn "B69_BOUNDARY:GERM:NOT_PASS"; err.flush

/-- Smoothness of the local coordinate expression of the original map. -/
private theorem chart_function_smooth (f : M → F) (q : M)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞ f q) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt (𝓡 4) q).symm) (extChartAt (𝓡 4) q q) := by
  have hs : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞
      (extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q q) := by
    apply (contMDiffWithinAt_extChartAt_symm_range q (mem_extChartAt_target q)).contMDiffAt
    rw [(𝓡 4).range_eq_univ]
    exact univ_mem
  have hc := hf.comp_of_eq hs (extChartAt_to_inv q)
  exact hc.contDiffAt

/-- The chart pullback of an actual differentiable tangent section is differentiable. -/
private theorem chart_field_differentiable
    (V : ∀ x : M, TangentSpace (𝓡 4) x) (q : M)
    (hV : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) M)) q) :
    DifferentiableAt ℝ (chartField q V) (extChartAt (𝓡 4) q q) := by
  have hV' := (hV.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (s := (Set.univ : Set M))
  have hp := MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_vectorField
    (I := 𝓡 4) (V := V) hV'
  simpa only [chartField, Set.preimage_univ, univ_inter, (𝓡 4).range_eq_univ,
    differentiableWithinAt_univ] using hp

run_cmd do let err ← IO.getStderr; err.putStrLn "B69_BOUNDARY:CHART_REGULARITY:NOT_PASS"; err.flush

/-- Transport a nested directional derivative through the fixed chart. -/
private theorem nested_directional_chart (f : M → F)
    (V W : ∀ x : M, TangentSpace (𝓡 4) x) (q : M)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞ f q)
    (hV : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) M)) q) :
    mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) f p (V p)) q (W q) =
      fderiv ℝ (fun y => fderiv ℝ (f ∘ (extChartAt (𝓡 4) q).symm) y
        (chartField q V y)) (extChartAt (𝓡 4) q q) (chartField q W (extChartAt (𝓡 4) q q)) := by
  let φ := extChartAt (𝓡 4) q
  let ξ := φ q
  let H : Model 4 → F := fun y => fderiv ℝ (f ∘ φ.symm) y (chartField q V y)
  let G : M → F := fun p => mvfderiv (𝓡 4) f p (V p)
  have hfhat : ContDiffAt ℝ ∞ (f ∘ φ.symm) ξ := chart_function_smooth f q hf
  have hVhat : DifferentiableAt ℝ (chartField q V) ξ := chart_field_differentiable V q hV
  have hd : DifferentiableAt ℝ (fderiv ℝ (f ∘ φ.symm)) ξ := by
    exact (hfhat.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hH : DifferentiableAt ℝ H ξ := hd.clm_apply hVhat
  have hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 4) φ q := by
    exact mdifferentiableAt_extChartAt (ChartedSpace.mem_chart_source q)
  have hchart : Tendsto φ (𝓝 q) (𝓝 ξ) := hφ.continuousAt.tendsto
  have hsource : φ.source ∈ 𝓝 q := by
    exact extChartAt_source_mem_nhds q
  have hgerm : G =ᶠ[𝓝 q] H ∘ φ := by
    filter_upwards [hchart.eventually (directional_chart_germ f V q hf), hsource] with p hp hs
    rw [φ.left_inv hs] at hp
    simpa only [G, H, Function.comp_apply] using hp
  have hHman : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, F) H ξ :=
    hH.mdifferentiableAt
  have hG : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) G q := by
    exact hgerm.mdifferentiableAt_iff.mpr (hHman.comp q hφ)
  have hderiv := hgerm.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, F))
  have hchain : mvfderiv (𝓡 4) (H ∘ φ) q =
      (mvfderiv 𝓘(ℝ, Model 4) H ξ).comp (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) φ q) := by
    exact mvfderiv_comp q hHman hφ
  have hW : chartField q W ξ = W q := by
    change (mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) φ.symm
      (Set.range (𝓡 4)) ξ).inverse (W (φ.symm ξ)) = W q
    rw [show φ.symm ξ = q from extChartAt_to_inv q]
    exact mfderivWithin_extChartAt_symm_inverse_apply (W q)
  have hphi : mfderiv (𝓡 4) 𝓘(ℝ, Model 4) φ q = ContinuousLinearMap.id ℝ _ := by
    exact mfderiv_extChartAt_self
  have heq : mvfderiv (𝓡 4) G q = mvfderiv (𝓡 4) (H ∘ φ) q := by
    ext z
    simp [mvfderiv, hderiv, NormedSpace.fromTangentSpace, tangentSpaceCastModel,
      tangentSpaceCast, ContinuousLinearMap.comp_assoc]
  rw [heq, hchain, hphi]
  rw [← hW]
  simp [mvfderiv_eq_fderiv, G, H, φ, ξ, NormedSpace.fromTangentSpace, tangentSpaceCastModel]

run_cmd do let err ← IO.getStderr; err.putStrLn "B69_BOUNDARY:NESTED_TRANSPORT:NOT_PASS"; err.flush

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- The original manifold derivative evaluates the bracket as the commutator
of the two original directional derivatives. -/
theorem mvfderiv_apply_mlieBracket : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F) (X Y : ∀ x : M, TangentSpace (𝓡 4) x) (q : M), ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞ f q → ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M)) q → ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) q → mvfderiv (𝓡 4) f q (VectorField.mlieBracket (𝓡 4) X Y q) = mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) f p (Y p)) q (X q) - mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) f p (X p)) q (Y q) := by
  intro M instTop instChart instMan F instAdd instSpace f X Y q hf hX hY
  let φ := extChartAt (𝓡 4) q
  let ξ := φ q
  have hfhat := chart_function_smooth f q hf
  have hXhat := chart_field_differentiable X q hX
  have hYhat := chart_field_differentiable Y q hY
  have hvector := VectorField.fderiv_apply_lieBracket
    (f := f ∘ φ.symm) (V := chartField q X) (W := chartField q Y)
    (x := ξ) (n := ∞) hfhat (by simp) hYhat hXhat
  have hleft : mvfderiv (𝓡 4) f q (VectorField.mlieBracket (𝓡 4) X Y q) =
      fderiv ℝ (f ∘ φ.symm) ξ
        (VectorField.lieBracket ℝ (chartField q X) (chartField q Y) ξ) := by
    have hsymm : MDifferentiableWithinAt 𝓘(ℝ, Model 4) (𝓡 4)
        φ.symm (Set.range (𝓡 4)) ξ :=
      mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target q)
    have hf' : MDifferentiableAt (𝓡 4) 𝓘(ℝ, F) f (φ.symm ξ) := by
      simpa [φ, ξ] using hf.mdifferentiableAt (by simp)
    have hchain := mvfderiv_comp_mfderivWithin (I := 𝓡 4)
      (I' := 𝓘(ℝ, Model 4)) ξ hf' hsymm (by
        rw [(𝓡 4).range_eq_univ]; exact uniqueMDiffWithinAt_univ 𝓘(ℝ, Model 4))
    rw [(𝓡 4).range_eq_univ, mvfderivWithin_univ, mvfderiv_eq_fderiv] at hchain
    have hbracket : VectorField.mlieBracket (𝓡 4) X Y q =
        VectorField.lieBracket ℝ (chartField q X) (chartField q Y) ξ := by
      rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply,
        mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id]
      simp only [ContinuousLinearMap.id_apply, Set.preimage_univ, univ_inter,
        (𝓡 4).range_eq_univ, VectorField.lieBracketWithin_univ]
      change VectorField.lieBracket ℝ
        (VectorField.mpullbackWithin 𝓘(ℝ, Model 4) (𝓡 4) φ.symm X Set.univ)
        (VectorField.mpullbackWithin 𝓘(ℝ, Model 4) (𝓡 4) φ.symm Y Set.univ) ξ = _
      simp only [chartField, (𝓡 4).range_eq_univ, φ]
    have hinv : mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) φ.symm
        (Set.range (𝓡 4)) ξ = ContinuousLinearMap.id ℝ _ := by
      exact mfderivWithin_range_extChartAt_symm
    rw [hbracket]
    rw [(𝓡 4).range_eq_univ, mfderivWithin_univ] at hinv
    rw [mfderivWithin_univ, hinv] at hchain
    have hpoint : φ.symm ξ = q := extChartAt_to_inv q
    rw [hpoint] at hchain
    have happly := congrArg (fun L : Model 4 →L[ℝ] F => L
      (VectorField.lieBracket ℝ (chartField q X) (chartField q Y) ξ)) hchain
    simpa [NormedSpace.fromTangentSpace, tangentSpaceCastModel] using! happly.symm
  rw [hleft, nested_directional_chart f Y X q hf hY,
    nested_directional_chart f X Y q hf hX]
  exact hvector

run_cmd do let err ← IO.getStderr; err.putStrLn "B69_BOUNDARY:WHOLE_DRAFT:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B69_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.ModelFourLieBracketDifferentiation
