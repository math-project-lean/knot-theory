import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14Endpoint

/- Same GG14 unit: identify the actual Banach-resolvent construction with
literal differentiated curves. This is an FTC/uniqueness bridge; construction
of the actual curves is already provided by the original-coefficient prefix. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
section FTC
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local instance readbackOperatorGroup : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance readbackOperatorSpace : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

theorem volterraProfileSolution_eq_curve
    (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) (hsmall : ‖A‖ < 1)
    (F : ℝ → E)
    (hF : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
      HasDerivAt F (A ⟨s, hs⟩ (F s)) s) :
    ∀ t : Icc (0 : ℝ) 1,
      volterraProfileSolution 0 1 (by norm_num) A
        (ContinuousMap.const _ (F 0)) t = F t := by
  have hc : ContinuousOn F (Icc (0 : ℝ) 1) :=
    fun s hs => (hF s hs).continuousAt.continuousWithinAt
  let G : C(Icc (0 : ℝ) 1,E) :=
    ⟨fun s => F s, continuousOn_iff_continuous_restrict.mp hc⟩
  let f : ℝ → E → E := fun s v => A (Set.projIcc 0 1 (by norm_num) s) v
  have hf : Continuous (Function.uncurry f) := by
    exact ((A.continuous.comp continuous_projIcc).comp continuous_fst).clm_apply continuous_snd
  have hfix : G = ContinuousMap.const _ (F 0) + volterraOperator 0 1 (by norm_num) A G := by
    apply ContinuousMap.ext
    intro t
    have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le t.property.1]
      intro s hs
      exact ⟨hs.1, hs.2.trans t.property.2⟩
    have hd : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
        HasDerivWithinAt F (f s (F s)) (uIcc (0 : ℝ) (t : ℝ)) s := by
      intro s hs
      have hh := (hF s (hsub hs)).hasDerivWithinAt (s := uIcc (0 : ℝ) (t : ℝ))
      simpa only [f, Set.projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) (hsub hs)] using hh
    have hp := ODE.picard_eq_of_hasDerivAt (f := f) (α := F) (u := Set.univ)
      (t₀ := 0) (t := (t : ℝ)) hf.continuousOn hd (by intro s hs; trivial)
    have hint : (∫ s in (0 : ℝ)..(t : ℝ), f s (F s)) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          A (Set.projIcc 0 1 (by norm_num) s) (G (Set.projIcc 0 1 (by norm_num) s)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      simp only [f, G, ContinuousMap.coe_mk,
        Set.projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) (hsub hs)]
      rfl
    change F t = F 0 + volterraOperator 0 1 (by norm_num) A G t
    rw [volterraOperator_apply]
    rw [← hint]
    exact hp.symm
  have h := volterraProfileSolution_unique 0 1 (by norm_num) A (by simpa using hsmall)
    (ContinuousMap.const _ (F 0)) G hfix
  intro t
  exact congrArg (fun H : C(Icc (0 : ℝ) 1,E) => H t) h
end FTC
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.volterraProfileSolution_eq_curve
