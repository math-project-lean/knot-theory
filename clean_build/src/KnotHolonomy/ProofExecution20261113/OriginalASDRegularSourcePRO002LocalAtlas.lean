import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualMeasures
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalCutoffs

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Handoff20261011
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open scoped Topology ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LocalAtlas
universe u v

/-- The uncut local target read is the literal extension by zero from the same
physical chart measure. The cutoff entrance and return retain the given scalar
profile, including their global almost-everywhere values. -/
theorem same_measurable_chart_target_has_actual_uncut_read_and_two_cutoffs
    (P N : Type) [MeasurableSpace P]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    (μ : Measure P) (V : Set P) (hV : MeasurableSet V)
    (χ : P → ℝ) (hχ : Measurable χ) (hb : ∀ p, |χ p| ≤ 1)
    (hoff : ∀ p ∉ V, χ p = 0) :
    let ν := Measure.comap (fun p : V => p.val) μ
    let Y := Lp N 2 μ
    let Ylocal := Lp N 2 ν
    let YL := ULift.{v} Ylocal
    let down : YL ≃L[ℝ] Ylocal :=
      (LinearIsometryEquiv.ulift ℝ Ylocal).toContinuousLinearEquiv
    ∃ (readN : YL →L[ℝ] Y) (retractN : Y →L[ℝ] YL)
      (tIn : Y →L[ℝ] YL) (tOut : YL →L[ℝ] Y),
      Function.Injective readN ∧
      retractN.comp readN = ContinuousLinearMap.id ℝ YL ∧
      (∀ f : YL, (fun p : V => readN f p.val) =ᵐ[ν] fun p => down f p) ∧
      (∀ f : YL, (fun p : P => readN f p) =ᵐ[μ.restrict Vᶜ] 0) ∧
      (∀ f : Y, (fun p : P => readN (tIn f) p) =ᵐ[μ]
        fun p => χ p • f p) ∧
      (∀ f : YL, (fun p : P => tOut f p) =ᵐ[μ]
        fun p => χ p • readN f p) ∧
      (∀ f : Y, (fun p : P => tOut (tIn f) p) =ᵐ[μ]
        fun p => χ p ^ 2 • f p) := by
  classical
  intro ν Y Ylocal YL down
  have he : MeasurableEmbedding (fun p : V => (p.val : P)) :=
    MeasurableEmbedding.subtype_coe hV
  let θ : P → ℝ := V.indicator (fun _ => 1)
  have hθ : Measurable θ := measurable_const.indicator hV
  have hθb : ∀ p, |θ p| ≤ 1 := by
    intro p
    by_cases hp : p ∈ V <;> simp [θ, hp]
  have hθoff : ∀ p ∉ range (fun p : V => (p.val : P)), θ p = 0 := by
    simpa only [Subtype.range_coe] using
      (show ∀ p ∉ V, θ p = 0 by intro p hp; simp [θ, hp])
  have base :=
    OriginalASDActualWeightedAtlasAndFredholm.original_chart_pullback_volume_and_frames_supply_the_literal_cutoff_read_and_return
      P V μ N N (fun p => p.val) he θ hθ hθb hθoff
      (fun _ => ContinuousLinearMap.id ℝ N) (fun _ => ContinuousLinearMap.id ℝ N)
      1 1 (by norm_num) (by norm_num) aestronglyMeasurable_const aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ => ⟨ContinuousLinearMap.norm_id_le,
        ContinuousLinearMap.norm_id_le, by simp, by simp⟩)
  obtain ⟨res, ext, sq, sqc, _, _, _, _, hres, hext, hextoff, _, hsqc, _, hrest⟩ := base.2.2
  have hresval (f : Y) : (fun p : V => res f p) =ᵐ[ν] fun p => f p.val := by
    simpa only [θ, Set.indicator_of_mem (show (↑_ : P) ∈ V from Subtype.property _),
      ContinuousLinearMap.id_apply, one_smul] using hres f
  have hextval (f : Ylocal) : (fun p : V => ext f p.val) =ᵐ[ν] fun p => f p := by
    simpa only [θ, Set.indicator_of_mem (show (↑_ : P) ∈ V from Subtype.property _),
      ContinuousLinearMap.id_apply, one_smul] using hext f
  have hextzero (f : Ylocal) : (fun p : P => ext f p) =ᵐ[μ.restrict Vᶜ] 0 := by
    simpa only [Subtype.range_coe] using hextoff f
  have hsquare : sqc = ContinuousLinearMap.id ℝ Ylocal := by
    ext f : 1
    change sqc f = f
    apply Lp.ext
    simpa only [θ, Set.indicator_of_mem (show (↑_ : P) ∈ V from Subtype.property _),
      one_pow, one_smul, ContinuousLinearMap.id_apply] using hsqc f
  have hrext : res.comp ext = ContinuousLinearMap.id ℝ Ylocal := hrest.trans hsquare
  have cuts :=
    OriginalASDActualWeightedAtlasAndFredholm.original_chart_pullback_volume_and_frames_supply_the_literal_cutoff_read_and_return
      P V μ N N (fun p => p.val) he χ hχ hb
      (by simpa only [Subtype.range_coe] using hoff)
      (fun _ => ContinuousLinearMap.id ℝ N) (fun _ => ContinuousLinearMap.id ℝ N)
      1 1 (by norm_num) (by norm_num) aestronglyMeasurable_const aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ => ⟨ContinuousLinearMap.norm_id_le,
        ContinuousLinearMap.norm_id_le, by simp, by simp⟩)
  obtain ⟨tin, tout, csq, csqc, _, _, _, _, htin, htout, htoutoff, hcsq, _, htsq, _⟩ := cuts.2.2
  have htinval (f : Y) : (fun p : V => tin f p) =ᵐ[ν] fun p => χ p.val • f p.val := by
    simpa only [ContinuousLinearMap.id_apply] using htin f
  have htoutval (f : Ylocal) : (fun p : V => tout f p.val) =ᵐ[ν] fun p => χ p.val • f p := by
    simpa only [ContinuousLinearMap.id_apply] using htout f
  have htoutzero (f : Ylocal) : (fun p : P => tout f p) =ᵐ[μ.restrict Vᶜ] 0 := by
    simpa only [Subtype.range_coe] using htoutoff f
  have hreadin (f : Y) : (fun p : P => ext (tin f) p) =ᵐ[μ] fun p => χ p • f p := by
    apply ae_of_ae_restrict_of_ae_restrict_compl V
    · apply (ae_restrict_iff_subtype hV).mpr
      exact (hextval (tin f)).trans (htinval f)
    · filter_upwards [hextzero (tin f), ae_restrict_mem hV.compl] with p hp hpV
      rw [hp, hoff p hpV, zero_smul]
      rfl
  have hreturn (f : Ylocal) : (fun p : P => tout f p) =ᵐ[μ]
      fun p => χ p • ext f p := by
    apply ae_of_ae_restrict_of_ae_restrict_compl V
    · apply (ae_restrict_iff_subtype hV).mpr
      filter_upwards [htoutval f, hextval f] with p hp heq
      rw [hp, heq]
    · filter_upwards [htoutzero f, ae_restrict_mem hV.compl] with p hp hpV
      rw [hp, hoff p hpV, zero_smul]
      rfl
  let readN : YL →L[ℝ] Y := ext.comp down.toContinuousLinearMap
  let retractN : Y →L[ℝ] YL := down.symm.toContinuousLinearMap.comp res
  let tIn : Y →L[ℝ] YL := down.symm.toContinuousLinearMap.comp tin
  let tOut : YL →L[ℝ] Y := tout.comp down.toContinuousLinearMap
  have hretract : retractN.comp readN = ContinuousLinearMap.id ℝ YL := by
    ext f : 1
    change down.symm (res (ext (down f))) = f
    have h := DFunLike.congr_fun hrext (down f)
    change res (ext (down f)) = down f at h
    rw [h, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨readN, retractN, tIn, tOut, ?_, hretract,
    fun f => hextval (down f), fun f => hextzero (down f), ?_,
    fun f => hreturn (down f), ?_⟩
  · intro f g hfg
    have h := congrArg retractN hfg
    simpa only [← ContinuousLinearMap.comp_apply, hretract, ContinuousLinearMap.id_apply] using h
  · intro f
    simpa only [readN, tIn, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using hreadin f
  · intro f
    have hs := DFunLike.congr_fun htsq f
    change tout (tin f) = csq f at hs
    simpa only [tOut, tIn, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, hs] using hcsq f

/-- Self-adjointness in the original spectral input identifies the same
minimal Hessian with its maximal physical weak graph, for arbitrary original
boundary and base point. -/
theorem same_original_end_minimal_hessian_has_its_actual_maximal_weak_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < (ν : ℝ))
    (zEnd : Bool → Circle) (e : Bool)
    (hSelf :
      (minimalHessian (ASDGeometry.endKnot (K := K) e) hν (zEnd e)
        (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2).adjoint =
      minimalHessian (ASDGeometry.endKnot (K := K) e) hν (zEnd e)
        (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2) :
    let T := minimalHessian (ASDGeometry.endKnot (K := K) e) hν (zEnd e)
      (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2
    maximalHessian (ASDGeometry.endKnot (K := K) e) hν (zEnd e)
      (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2 = T ∧
    ∀ x y : H (ASDGeometry.endKnot (K := K) e) (ν : ℝ),
      (x,y) ∈ T.graph ↔
      (x,y) ∈ nativeWeakHessianGraph (ASDGeometry.endKnot (K := K) e) hν (zEnd e)
        (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2 := by
  intro T
  have hm := (native_minimalHessian_adjoint_eq_maximal (ASDGeometry.endKnot (K := K) e)
    hν (zEnd e) (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2).symm.trans hSelf
  refine ⟨hm, ?_⟩
  intro x y
  have hg := maximalHessian_graph (ASDGeometry.endKnot (K := K) e)
    hν (zEnd e) (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2
  rw [hm] at hg
  exact Iff.of_eq (congrArg (fun U => (x,y) ∈ U) hg)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LocalAtlas
