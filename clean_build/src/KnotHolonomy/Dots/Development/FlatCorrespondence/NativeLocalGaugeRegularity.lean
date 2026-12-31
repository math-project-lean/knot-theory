import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeFrameGaugeGerms

/-! Genuine native regularity on actual open frame domains, using the native
tangent map within the open set and a proved derivative identification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

/-- Actual vector-valued derivative evaluation is smooth on an open domain.
The native within derivative is proved equal to the true derivative there. -/
theorem native_mvfderiv_evaluation_contMDiffOn (s : Set M) (hs : IsOpen s)
    (f : M → V) (hf : ContMDiffOn I 𝓘(ℝ, V) ∞ f s) :
    ContMDiffOn I.tangent 𝓘(ℝ, V) ∞
      (fun z : TangentBundle I M => mvfderiv I f z.proj z.2)
      ((fun z : TangentBundle I M => z.proj) ⁻¹' s) := by
  have h := (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V) (n := ∞)).comp_contMDiffOn
    (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn)
  apply h.congr
  intro z hz
  change mvfderiv I f z.proj z.2 = mvfderivWithin I f s z.proj z.2
  simp only [mvfderiv, mvfderivWithin, mfderivWithin_of_mem_nhds (hs.mem_nhds hz)]

/-- Genuine local frame regularity suffices for local tangent-evaluation
smoothness of its native zero gauge, on the same actual open frame domain. -/
theorem nativeZeroGauge_contMDiffOn (s : Set M) (hs : IsOpen s) (F : M → SU2)
    (hF : ContMDiffOn I 𝓘(ℝ, Matrix2) ∞ (fun x => (F x : Matrix2)) s) :
    ContMDiffOn I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => manifoldGaugeTransform I 0 F z.proj z.2)
      ((fun z : TangentBundle I M => z.proj) ⁻¹' s) := by
  have hb : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace I)
  have hi := matrix_conjTranspose_contDiff.contMDiff.comp_contMDiffOn
    (hF.comp hb.contMDiffOn (fun _ hz => hz))
  have hd := native_mvfderiv_evaluation_contMDiffOn I s hs (fun x => (F x : Matrix2)) hF
  have hm := (matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd).contMDiff.comp_contMDiffOn
    (hd.prodMk_space hi)
  convert! hm.neg using 1
  funext z
  simp only [manifoldGaugeTransform_apply, Pi.zero_apply, zero_apply, mul_zero, zero_mul, zero_sub]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
