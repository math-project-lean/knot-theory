import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity
import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Manifold ContDiff
open Bundle Manifold Set Filter Topology Function Module
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry

run_cmd Lean.logInfo "LOCAL_TANGENT_BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem local_mvfderiv_evaluation_contMDiffOn
    (U : Set M) (hU : IsOpen U) (σ : M → F)
    (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, F) ∞ σ U) :
    ContMDiffOn (𝓡 n).tangent 𝓘(ℝ, F) ∞
      (fun z : TangentBundle (𝓡 n) M => mvfderiv (𝓡 n) σ z.proj z.2)
      ((π (Model n) (TangentSpace (𝓡 n))) ⁻¹' U) := by
  have ht := hσ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hv := (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F) (n := ∞)).comp_contMDiffOn ht
  apply hv.congr
  intro z hz
  change (mfderiv (𝓡 n) 𝓘(ℝ, F) σ z.proj) z.2 =
    (mfderivWithin (𝓡 n) 𝓘(ℝ, F) σ U z.proj) z.2
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hz)]

run_cmd Lean.logInfo "LOCAL_TANGENT_EVALUATION_BODY_END_NOT_PASS"

theorem local_tangentForm_section_contMDiffOn_of_evaluation
    (U : Set M) (hU : IsOpen U)
    (A : (q : M) → TangentSpace (𝓡 n) q →L[ℝ] F)
    (hA : ContMDiffOn (𝓡 n).tangent 𝓘(ℝ, F) ∞
      (fun z : TangentBundle (𝓡 n) M => A z.proj z.2)
      ((π (Model n) (TangentSpace (𝓡 n))) ⁻¹' U)) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n →L[ℝ] F)) ∞
      (fun q => (⟨q, A q⟩ : Bundle.TotalSpace (Model n →L[ℝ] F)
        (fun q : M => TangentSpace (𝓡 n) q →L[ℝ] F))) U := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n →L[ℝ] F) ∞
    (fun y => ContinuousLinearMap.inCoordinates (Model n) (TangentSpace (𝓡 n)) F
      (Bundle.Trivial M F) x y x y (A y)) x
  apply contMDiffAt_clm_apply_iff.mpr
  intro w
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n) (M := M)) x
  have hex : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) x
  have he : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, Model n)) (𝓡 n).tangent ∞
      e.toOpenPartialHomeomorph.symm (x, w) :=
    (e.contMDiffOn_symm (IB := 𝓡 n) (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.mpr hex))
  have hframe := he.comp x (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
  have hmem : e.toOpenPartialHomeomorph.symm (x, w) ∈
      (π (Model n) (TangentSpace (𝓡 n))) ⁻¹' U := by
    change (e.toOpenPartialHomeomorph.symm (x, w)).proj ∈ U
    rw [e.proj_symm_apply (e.mem_target.mpr hex)]
    exact hx
  have hopen : IsOpen ((π (Model n) (TangentSpace (𝓡 n))) ⁻¹' U) :=
    hU.preimage (FiberBundle.continuous_proj (Model n) (TangentSpace (𝓡 n)))
  have hvalue := ((hA _ hmem).contMDiffAt (hopen.mem_nhds hmem)).comp x hframe
  apply hvalue.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hex] with y hy
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply, Function.comp_apply, id_eq]
  change A y (e.symmL ℝ y w) = _
  rw [e.symmL_apply hy, ← e.mk_symm hy w]

run_cmd Lean.logInfo "LOCAL_TANGENT_SECTION_BODY_END_NOT_PASS"

theorem local_mvfderiv_apply_contMDiffOn
    (U : Set M) (hU : IsOpen U) (σ : M → F)
    (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, F) ∞ σ U)
    (X : (q : M) → TangentSpace (𝓡 n) q)
    (hX : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, F) ∞ (fun q => mvfderiv (𝓡 n) σ q (X q)) U := by
  exact (local_mvfderiv_evaluation_contMDiffOn U hU σ hσ).comp hX (fun q hq => hq)

run_cmd Lean.logInfo "LOCAL_TANGENT_SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
