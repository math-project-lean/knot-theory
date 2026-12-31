import Pro002Resume.OriginalSmoothRankOneNativeHom

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002Resume.OriginalNativeOneFormSmoothCriterion

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth evaluation on the actual tangent bundle makes the same
fiberwise linear form a smooth native one-form. The proof uses local
tangent trivializations and the finite-dimensional operator criterion;
it does not choose a preferred frame or assert its measurability. -/
theorem native_one_form_smooth_of_smooth_tangent_evaluation
    (β : ∀ b : M, TangentSpace (𝓡 n) b →L[ℝ] F)
    (hβ : ContMDiff (𝓡 n).tangent 𝓘(ℝ,F) ∞
      (fun u : TangentBundle (𝓡 n) M => β u.proj u.2)) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n →L[ℝ] F)) ∞
      (fun b => (⟨b,β b⟩ : TotalSpace (Model n →L[ℝ] F)
        (fun b => TangentSpace (𝓡 n) b →L[ℝ] F))) := by
  intro a
  let c := extChartAt (𝓡 n) a
  let t := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  let U := c.target ∩ c.symm ⁻¹' t.baseSet
  let H : Model n → Model n →L[ℝ] F :=
    fun z => (β (c.symm z)).comp (t.symmL ℝ (c.symm z))
  have hca : c.symm (c a) = a := c.left_inv (mem_extChartAt_source a)
  have hpre : c.symm ⁻¹' t.baseSet ∈ 𝓝 (c a) := by
    apply (continuousAt_extChartAt_symm (I := 𝓡 n) a).preimage_mem_nhds
    rw [hca]
    exact t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ a)
  have hU : U ∈ 𝓝 (c a) :=
    inter_mem (extChartAt_target_mem_nhds (I := 𝓡 n) a) hpre
  have hH : ContDiffOn ℝ ∞ H U := by
    apply contDiffOn_clm_apply.mpr
    intro v z hz
    let q := c.symm z
    have hconst : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
        (fun b : M => (⟨b,v⟩ : TotalSpace (Model n) (Bundle.Trivial M (Model n)))) q := by
      apply (Bundle.contMDiffAt_totalSpace (IB := 𝓡 n)
        (F := Model n) (E := Bundle.Trivial M (Model n))).mpr
      exact ⟨contMDiffAt_id,contMDiffAt_const⟩
    have hlift : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
        (fun b : M => (⟨b,t.symmL ℝ b v⟩ : TangentBundle (𝓡 n) M)) q :=
      (t.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞) hz.2).clm_bundle_apply hconst
    have heval : ContMDiffAt (𝓡 n) 𝓘(ℝ,F) ∞
        (fun b : M => β b (t.symmL ℝ b v)) q :=
      (hβ (⟨q,t.symmL ℝ q v⟩ : TangentBundle (𝓡 n) M)).comp q hlift
    have hchart : ContMDiffAt 𝓘(ℝ,Model n) (𝓡 n) ∞ c.symm z :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a z hz.1).contMDiffAt
        (extChartAt_target_mem_nhds' hz.1)
    exact (heval.comp z hchart).contDiffAt.contDiffWithinAt
  have hread (b : M) :
      (trivializationAt (Model n →L[ℝ] F)
        (fun b => TangentSpace (𝓡 n) b →L[ℝ] F) a
          (⟨b,β b⟩ : TotalSpace (Model n →L[ℝ] F)
            (fun b => TangentSpace (𝓡 n) b →L[ℝ] F))).2 =
        (β b).comp (t.symmL ℝ b) := by
    change ((Bundle.Trivial.trivialization M F).continuousLinearMapAt ℝ b).comp
      ((β b).comp (t.symmL ℝ b)) = _
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization,ContinuousLinearMap.id_comp]
  apply (Bundle.contMDiffAt_section (IB := 𝓡 n) (F := Model n →L[ℝ] F)
    (E := fun b => TangentSpace (𝓡 n) b →L[ℝ] F) (n := ∞) (s := β) a).mpr
  simp only [hread]
  rw [contMDiffAt_iff_source, (𝓡 n).range_eq_univ, contMDiffWithinAt_univ]
  exact (hH.contDiffAt hU).contMDiffAt

end Pro002Resume.OriginalNativeOneFormSmoothCriterion
