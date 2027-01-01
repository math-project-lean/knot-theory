import KnotHolonomy.ContractRevision20261024.NativeCartanTangentTensor
import KnotHolonomy.ContractRevision20261024.NativeTensorSectionRegularity
import KnotHolonomy.ContractRevision20261024.NativeComplexCartanScalar
import KnotHolonomy.ContractRevision20261024.NativeComplexGlobalFrame

/-!
The literal pointwise native line-unit Cartan scalar agrees locally with
the scalar computed in a single fixed smooth line frame. Both tangent
slots and the original local extensions are preserved. No continuity of
the pointwise atlas choice and no curvature or integrability conclusion
is supplied as an assumption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold Filter FiberBundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexCurvatureLocalFrame
open NativeCovariantLocalization NativeComplexGlobalFrame NativeComplexConnectionLocality
open NativeCovariantCartanLocality NativeCartanTangentTensor NativeComplexCartanScalar
open NativeTensorSectionRegularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] [∀ p, NormedSpace ℝ (V p)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
  (b : CovariantDerivative I ℂ V) [b.ContMDiffCovariantDerivative ∞]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
  [∀ p, NormedSpace ℝ (V p)] in
private theorem complex_smul_smooth {f : M → ℂ} {s : ∀ p, V p}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s)) :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% (fun q => f q • s q)) :=
  contMDiffOn_univ.mp (complex_smul_contMDiffOn I hf.contMDiffOn hs.contMDiffOn)

omit [I.Boundaryless] [VectorBundle ℂ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
  [∀ p, NormedSpace ℂ (V p)] in
theorem cartanTensor_congr_germ {s t : ∀ p, V p}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s))
    (ht : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% t))
    {p : M} (hst : ∀ᶠ q in 𝓝 p, s q = t q) (u v : TangentSpace I p) :
    cartanTensor I b hs p u v = cartanTensor I b ht p u v := by
  obtain ⟨X, hX, hx⟩ := exists_smooth_section_value I (F := E) u
  obtain ⟨Y, hY, hy⟩ := exists_smooth_section_value I (F := E) v
  rw [← hx, ← hy, cartanTensor_apply I b hs
    ((hX p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp)),
    cartanTensor_apply I b ht
      ((hX p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp))]
  apply cartan_eq_smooth_replacement I b
  · exact Filter.Eventually.of_forall (fun q => (hs q).mdifferentiableAt (by simp))
  · exact ht
  · exact hst
  · exact hX
  · exact hY
  · exact Filter.EventuallyEq.rfl
  · exact Filter.EventuallyEq.rfl

omit [ContMDiffVectorBundle ∞ ℂ V I] in
theorem cartanTensor_complex_smul (hC : GlobalComplexLeibniz I b)
    (f : M → ℂ) (s : ∀ p, V p)
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s))
    (p : M) (u v : TangentSpace I p) :
    cartanTensor I b (complex_smul_smooth I hf hs) p u v =
      f p • cartanTensor I b hs p u v := by
  obtain ⟨X, hX, hx⟩ := exists_smooth_section_value I (F := E) u
  obtain ⟨Y, hY, hy⟩ := exists_smooth_section_value I (F := E) v
  rw [← hx, ← hy, cartanTensor_apply I b (complex_smul_smooth I hf hs)
    ((hX p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp)),
    cartanTensor_apply I b hs
      ((hX p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp))]
  exact cartan_complex_smul I b hC f s hf hs X Y hX hY p

theorem cartanTensor_localFrame (hC : GlobalComplexLeibniz I b)
    (x : M) {s t : ∀ p, V p}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s))
    (ht : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% t))
    {p : M} (hp : p ∈ (trivializationAt ℂ V x).baseSet)
    (htg : ∀ᶠ q in 𝓝 p, t q = (trivializationAt ℂ V x).symmL ℂ q 1)
    (u v : TangentSpace I p) :
    cartanTensor I b hs p u v =
      localCoefficient (V := V) x s p • cartanTensor I b ht p u v := by
  let e := trivializationAt ℂ V x
  obtain ⟨c, hc, hcg⟩ := exists_smooth_function_germ_on_open I e.open_baseSet
    (localCoefficient_smooth I x hs) hp
  have hsg : ∀ᶠ q in 𝓝 p, s q = c q • t q := by
    filter_upwards [hcg, htg, e.open_baseSet.mem_nhds hp] with q hcq htq hq
    rw [hcq, htq]
    change s q = e.continuousLinearMapAt ℂ q (s q) • e.symmL ℂ q 1
    rw [← map_smul, smul_eq_mul, mul_one, e.symmL_continuousLinearMapAt hq]
  rw [cartanTensor_congr_germ I b hs (complex_smul_smooth I hc ht) hsg,
    cartanTensor_complex_smul I b hC c t hc ht, hcg.self_of_nhds]

def scalarCurvature (p : M) (u v : TangentSpace I p) : ℂ :=
  lineCoordinates (V := V) p
    (cartan I b (extend E u) (extend E v) (extend ℂ (lineUnit (V := V) p)) p)

omit [I.Boundaryless] in
theorem scalarCurvature_eq_smoothFrame (p : M) (u v : TangentSpace I p) :
    scalarCurvature I b p u v = lineCoordinates (V := V) p
      (cartanTensor I b (smoothFrame_contMDiff I (V := V) p) p u v) := by
  obtain ⟨X, hX, hgX⟩ := exists_smooth_section_extend_germ I (F := E) u
  obtain ⟨Y, hY, hgY⟩ := exists_smooth_section_extend_germ I (F := E) v
  have hx : X p = u := by simpa using hgX.self_of_nhds
  have hy : Y p = v := by simpa using hgY.self_of_nhds
  have hlocal : cartan I b (extend E u) (extend E v)
      (extend ℂ (lineUnit (V := V) p)) p =
      cartan I b X Y (smoothFrame I (V := V) p) p := by
    apply cartan_eq_smooth_replacement I b
    · exact extend_eventually_mdifferentiable I (F := ℂ) (lineUnit (V := V) p)
    · exact smoothFrame_contMDiff I p
    · exact (smoothFrame_extend_germ I (V := V) p).mono (fun q hq => hq.symm)
    · exact hX
    · exact hY
    · exact hgX.mono (fun q hq => hq.symm)
    · exact hgY.mono (fun q hq => hq.symm)
  unfold scalarCurvature
  rw [hlocal, ← hx, ← hy, cartanTensor_apply I b
    (smoothFrame_contMDiff I (V := V) p)
    ((hX p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp))]

omit [T2Space M] [VectorBundle ℝ ℂ V] [∀ p, NormedSpace ℝ (V p)] in
private theorem coordinates_cancel (p : M) (L : V p →L[ℂ] ℂ) (z : V p) :
    lineCoordinates (V := V) p (L (lineUnit (V := V) p) • z) = L z := by
  rw [map_smul]
  change L (lineUnit (V := V) p) * lineCoordinates (V := V) p z = L z
  rw [mul_comm, ← smul_eq_mul, ← map_smul, lineUnit_generates]

theorem scalarCurvature_localFrame (hC : GlobalComplexLeibniz I b) (x : M) :
    ∀ᶠ p in 𝓝 x, ∀ u v : TangentSpace I p,
      scalarCurvature I b p u v =
        (trivializationAt ℂ V x).continuousLinearMapAt ℂ p
          (cartanTensor I b (smoothFrame_contMDiff I (V := V) x) p u v) := by
  let e := trivializationAt ℂ V x
  filter_upwards [(smoothFrame_trivialization_germ I (V := V) x).eventually_nhds,
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ℂ V x)] with p htg hp
  intro u v
  rw [scalarCurvature_eq_smoothFrame,
    cartanTensor_localFrame I b hC x (smoothFrame_contMDiff I (V := V) p)
      (smoothFrame_contMDiff I (V := V) x) hp htg]
  change lineCoordinates (V := V) p
    (e.continuousLinearMapAt ℂ p (smoothFrame I (V := V) p p) •
      cartanTensor I b (smoothFrame_contMDiff I (V := V) x) p u v) = _
  rw [smoothFrame_value]
  exact coordinates_cancel p (e.continuousLinearMapAt ℂ p) _

omit [I.Boundaryless] [VectorBundle ℂ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
  [∀ p, NormedSpace ℂ (V p)] in
theorem cartanTensor_smooth {s : ∀ p, V p}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℂ)) ∞
      (fun p => (⟨p, cartanTensor I b hs p⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℂ)
        (fun q => TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] V q))) :=
  bilinear_section_smooth_of_field_evaluations I (cartanTensor I b hs)
    (fun X Y hX hY => cartanTensor_evaluation_smooth I b hs X Y hX hY)

end KnotHolonomy.ContractRevision20261024.NativeComplexCurvatureLocalFrame
