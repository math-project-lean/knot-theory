import KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
open Set Filter Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarExteriorDerivativeVanishesOnItsActualAxisCover
universe u

def ExpectedOriginalScalarExteriorDerivativeVanishesOnItsActualAxisCover : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (N : TopologicalSpace.Opens (Completion.Ambient disk))
      (b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ a : ASDGeometry.Complement G,
        let c := extChartAt (𝓡 4) a
        let φ := c.symm
        let dφ := fun z : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
        let α : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) := fun z : Model 4 =>
          (b (φ z)).compContinuousLinearMap (dφ z)
        ∃ W : Set (Model 4), IsOpen W ∧ c a ∈ W ∧ W ⊆ c.target ∧
          ContDiffOn ℝ ∞ α W ∧ ∀ w ∈ W, extDeriv α w = 0) →
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let UN := U ∩ ASDGeometry.uniformizingMap G ν C.chart ⁻¹' (N : Set (Completion.Ambient disk))
        IsOpen UN →
        ∀ f : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ f U →
          (∀ (z : ASDAdjoint.OffAxisSource ν C.chart),
            (ASDAdjoint.coverPoint ν C.chart z).val ∈ N →
            ∀ v : Fin 2 → Model 4,
              f z.val v = b (ASDAdjoint.coverPoint ν C.chart z)
                (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) →
          ∀ z ∈ UN, extDeriv f z = 0

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_complement_uniformizing_map_smooth_local_inverse
    original_complement_cover_mfderiv_eq_native_coverTangent)

open private actual_cover_chart_smooth assemble_ordinary_chart tangent_transport_model from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisTensorDescentHasNativeSmoothness

open private actual_off_axis_source_dense_in_uniformizing_source from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem scalar_form_transport {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (b : ∀ p : M, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ)
    {p q : M} (hpq : p = q) (v : Fin 2 → TangentSpace (𝓡 4) p) :
    b q (fun i => Eq.mp (congrArg (fun x : M => TangentSpace (𝓡 4) x) hpq) (v i)) =
      b p v := by
  subst q
  rfl

/-- Closedness on each smooth off-axis chart, followed by continuity on the original
open part of the full source, including the axis. -/
theorem the_same_scalar_exterior_derivative_vanishes_on_its_actual_axis_cover :
    ExpectedOriginalScalarExteriorDerivativeVanishesOnItsActualAxisCover.{u} := by
  intro K disk ν omega S G hν N b hClosed s C U UN hUN f hf hRead
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let A : Set (Model 4) := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  have hAOpen : IsOpen A := C.offAxis_open
  have hOff : EqOn (extDeriv f) (fun _ => 0) (UN ∩ A) := by
    intro z hz
    let z₀ : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z, hz.2⟩
    let q := ASDAdjoint.coverPoint ν C.chart z₀
    let c := extChartAt (𝓡 4) q
    let dφ := fun y : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm y
    let α : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) :=
      fun y => (b (c.symm y)).compContinuousLinearMap (dφ y)
    obtain ⟨W, hW, hWq, _, hα, hDα⟩ := hClosed q
    obtain ⟨l, hlz, hlVal, _, _⟩ :=
      original_complement_uniformizing_map_smooth_local_inverse G (Nat.ne_of_gt hν) C.chart z₀
    have hlSmooth := actual_cover_chart_smooth G (Nat.ne_of_gt hν) C.chart A hAOpen rfl l hlVal
    obtain ⟨e, hez, heSub, heTarget, heSmooth, _, heFormula⟩ :=
      assemble_ordinary_chart A hAOpen z hz.2 l hlz q (hlVal z₀ hlz)
        univ isOpen_univ (mem_univ q) hlSmooth
    let t (w : Model 4) (hw : w ∈ e.source) : ASDAdjoint.OffAxisSource (G := G) ν C.chart :=
      ⟨w, (heSub hw).2⟩
    have hCenter : e z = c q :=
      (heFormula z hez).2.trans (congrArg c (hlVal z₀ hlz))
    have heW : e z ∈ W := hCenter.symm ▸ hWq
    have heAt := heSmooth.contDiffAt (e.open_source.mem_nhds hez)
    have hαAt : DifferentiableAt ℝ α (e z) :=
      (hα.contDiffAt (hW.mem_nhds heW)).differentiableAt (by simp)
    let r := c.symm ∘ (e : Model 4 → Model 4)
    have hBase (w : Model 4) (hw : w ∈ e.source) :
        r w = ASDAdjoint.coverPoint ν C.chart (t w hw) := by
      change c.symm (e w) = _
      rw [(heFormula w hw).2, c.left_inv (heFormula w hw).1]
      exact hlVal (t w hw) (heSub hw).1
    have hReadTangent (w : Model 4) (hw : w ∈ e.source) (v : Model 4) :
        ASDAdjoint.coverTangent ν C.chart (t w hw) v =
          Eq.mp (congrArg (fun p : ASDGeometry.Complement G => TangentSpace (𝓡 4) p) (hBase w hw))
            (dφ (e w) (fderiv ℝ (e : Model 4 → Model 4) w v)) := by
      have heAtw := heSmooth.contDiffAt (e.open_source.mem_nhds hw)
      have hφ : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ c.symm (e w) :=
        (contMDiffOn_extChartAt_symm q).contMDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (heTarget (e.map_source hw)).1)
      have hr : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ r w :=
        hφ.comp w heAtw.contMDiffAt
      have hGerm : (Subtype.val ∘ r : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 w]
          ASDGeometry.uniformizingMap G ν C.chart := by
        filter_upwards [e.open_source.mem_nhds hw] with x hx
        exact congrArg Subtype.val (hBase x hx)
      have hNative := original_complement_cover_mfderiv_eq_native_coverTangent
        G ν C.chart (t w hw) r hr hGerm v
      have hComp := mfderiv_comp w (hφ.mdifferentiableAt (by simp))
        (heAtw.contMDiffAt.mdifferentiableAt (by simp))
      have hCompv := congrArg
        (fun op => op ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) hComp
      have hModel :
          mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (e : Model 4 → Model 4) w
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v) =
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e w)).symm
              (fderiv ℝ (e : Model 4 → Model 4) w v) := by
        rw [mfderiv_eq_fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply]
      rw [← hNative]
      have hValue : (show Model 4 from mfderiv 𝓘(ℝ, Model 4) (𝓡 4) r w
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) =
          (show Model 4 from dφ (e w) (fderiv ℝ (e : Model 4 → Model 4) w v)) := by
        calc
          _ = (show Model 4 from dφ (e w) (mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4)
              (e : Model 4 → Model 4) w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))) := hCompv
          _ = _ := congrArg (fun v' => (show Model 4 from dφ (e w) v')) hModel
      exact hValue.trans (tangent_transport_model (hBase w hw) _).symm
    let pullback : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) :=
      fun w => (α (e w)).compContinuousLinearMap (fderiv ℝ (e : Model 4 → Model 4) w)
    have hSame : f =ᶠ[𝓝 z] pullback := by
      filter_upwards [e.open_source.mem_nhds hez, hUN.mem_nhds hz.1] with w hw hwN
      have htN : (ASDAdjoint.coverPoint ν C.chart (t w hw)).val ∈ N := hwN.2
      apply ContinuousAlternatingMap.ext
      intro v
      change f w v = b (r w)
        (fun i => dφ (e w) (fderiv ℝ (e : Model 4 → Model 4) w (v i)))
      rw [hRead (t w hw) htN v, funext (fun i => hReadTangent w hw (v i))]
      exact scalar_form_transport b (hBase w hw) _
    have hPullback := extDeriv_pullback hαAt heAt (by simp)
    change extDeriv pullback z = _ at hPullback
    change extDeriv f z = 0
    rw [hSame.extDeriv_eq, hPullback, hDα (e z) heW]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have hFDeriv : ContinuousOn (fderiv ℝ f) UN :=
    (hf.mono inter_subset_left).continuousOn_fderiv_of_isOpen hUN (by simp)
  have hCont : ContinuousOn (extDeriv f) UN :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 2) ℝ (Model 4) ℝ).continuous.comp_continuousOn
      hFDeriv
  have hDense : UN ⊆ closure (UN ∩ A) := by
    intro z hz
    exact hUN.inter_closure ⟨hz, actual_off_axis_source_dense_in_uniformizing_source C.chart hz.1⟩
  exact hOff.of_subset_closure hCont continuousOn_const inter_subset_left hDense

end KnotHolonomy.ProofExecution20261113.OriginalScalarExteriorDerivativeVanishesOnItsActualAxisCover
