import KnotHolonomy.ContractRevision20261024.NativeCovariantAlongSmooth

/-!
Cartan comparison for the SAME native reduced line and its actual complex
dual. For smooth unit-frame germs, evaluation is locally constant; the
four evaluation derivative identities then cancel the mixed terms. The
dual connection and its smoothness are construction outputs consumed by
this lemma, not new hypotheses in the original 03.06 input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCPDualCartan
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open CPDualCharacteristicNumbers NativeCPDualGeometry NativeCPDualEvaluation
open NativeCovariantAlongSmooth

private theorem derivative_zero_of_constant_germ
    {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : M → G} {x : M} {c : G} (h : g =ᶠ[𝓝 x] fun _ => c) :
    mvfderiv I g x = 0 := by
  have hd := h.mfderiv_eq (I := I) (I' := 𝓘(ℝ, G))
  simp only [mvfderiv, hd, mfderiv_const, ContinuousLinearMap.comp_zero]

private theorem derivative_eventually_zero_of_constant_germ
    {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : M → G} {x : M} {c : G} (h : g =ᶠ[𝓝 x] fun _ => c) :
    ∀ᶠ q in 𝓝 x, mvfderiv I g q = 0 := by
  filter_upwards [eventually_eventually_nhds.2 h] with q hq
  exact derivative_zero_of_constant_germ I hq

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

theorem curvature_pair_of_locally_constant
    (hC : C.Conditions) (b : Connection S C (canonicalGeometry S C))
    (hb : letI := S.completion.surfaceCharts
      letI := S.completion.surfaceManifold
      letI := totalTopology S C
      letI := (canonicalGeometry S C).fiberBundle
      letI := (canonicalGeometry S C).realBundle
      CovariantDerivative.ContMDiffCovariantDerivative b ∞)
    (hdual : DualConnectionCondition S C (canonicalGeometry S C) b) :
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    ∀ (X Y : ∀ p : Completion.Surface d, TangentSpace (𝓡 2) p),
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% X) →
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% Y) →
      ∀ (f : Section S)
        (s : ASDCharacteristicNumbers.ReducedSection S.bundle (R := S.normalReduction)),
      SmoothSection S C (canonicalGeometry S C) f →
      ASDCharacteristicNumbers.SmoothReducedSection S.bundle C.reducedLine s →
      ∀ (x : Completion.Surface d) (c : ℂ),
      (fun q => f q (s q)) =ᶠ[𝓝 x] (fun _ => c) →
      (curvatureAction S C (canonicalGeometry S C) b X Y f x) (s x) =
        -f x (ASDCharacteristicNumbers.reducedCurvatureAction S.bundle C.reducedLine
          C.lineReference X Y s x) := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := totalTopology S C
  letI := (canonicalGeometry S C).fiberBundle
  letI := (canonicalGeometry S C).complexBundle
  letI := (canonicalGeometry S C).realBundle
  letI := (canonicalGeometry S C).smoothBundle
  letI := C.reducedLine.fiberBundle
  letI := C.reducedLine.complexBundle
  letI := C.reducedLine.realBundle
  letI := C.reducedLine.smoothBundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative b ∞ := hb
  letI : CovariantDerivative.ContMDiffCovariantDerivative C.lineReference ∞ := hC.line.1.1
  intro X Y hX hY f s hf hs x c hconst
  have hz := derivative_eventually_zero_of_constant_germ (𝓡 2) hconst
  have hsecond (U V : ∀ p : Completion.Surface d, TangentSpace (𝓡 2) p)
      (hV : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% V)) :
      ((b (fun q => b f q (V q)) x (U x)) (s x) +
        (b f x (V x)) (C.lineReference s x (U x))) +
      ((b f x (U x)) (C.lineReference s x (V x)) +
        f x (C.lineReference (fun q => C.lineReference s q (V q)) x (U x))) = 0 := by
    let fV : Section S := fun q => b f q (V q)
    let sV : ASDCharacteristicNumbers.ReducedSection S.bundle (R := S.normalReduction) :=
      fun q => C.lineReference s q (V q)
    have hfV : SmoothSection S C (canonicalGeometry S C) fV := by
      apply covariantAlong_smooth (𝓡 2) (M := Completion.Surface d)
        (F := Model) (V := Fiber S) b (s := f) (X := V)
      · exact hf
      · exact hV
    have hsV : ASDCharacteristicNumbers.SmoothReducedSection S.bundle C.reducedLine sV := by
      apply covariantAlong_smooth (𝓡 2) (M := Completion.Surface d)
        (F := ℂ) (V := NativeFiber S) C.lineReference (s := s) (X := V)
      · exact hs
      · exact hV
    have hzero : (fun q => fV q (s q) + f q (sV q)) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [hz] with q hq
      dsimp only [fV, sV]
      rw [← hdual f s hf hs q (V q)]
      simpa only [ContinuousLinearMap.zero_apply] using congrArg
        (fun L : TangentSpace (𝓡 2) q →L[ℝ] ℂ => L (V q)) hq
    have hd := derivative_zero_of_constant_germ (𝓡 2) hzero
    have hleft := (smooth_evaluation S C fV s hfV hs).mdifferentiable (by simp) x
    have hright := (smooth_evaluation S C f sV hf hsV).mdifferentiable (by simp) x
    change mvfderiv (𝓡 2) ((fun q => fV q (s q)) + (fun q => f q (sV q))) x = 0 at hd
    rw [mvfderiv_add hleft hright] at hd
    have he := congrArg (fun L : TangentSpace (𝓡 2) x →L[ℝ] ℂ => L (U x)) hd
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply] at he
    rw [hdual fV s hfV hs x (U x), hdual f sV hf hsV x (U x)] at he
    exact he
  have hxy := hsecond X Y hY
  have hyx := hsecond Y X hX
  have hbr := derivative_zero_of_constant_germ (𝓡 2) hconst
  have hzbr := congrArg (fun L : TangentSpace (𝓡 2) x →L[ℝ] ℂ =>
    L (_root_.VectorField.mlieBracket (𝓡 2) X Y x)) hbr
  simp only [ContinuousLinearMap.zero_apply] at hzbr
  rw [hdual f s hf hs x (_root_.VectorField.mlieBracket (𝓡 2) X Y x)] at hzbr
  change (b (fun q => b f q (Y q)) x (X x) - b (fun q => b f q (X q)) x (Y x) -
      b f x (_root_.VectorField.mlieBracket (𝓡 2) X Y x)) (s x) =
    -f x (C.lineReference (fun q => C.lineReference s q (Y q)) x (X x) -
      C.lineReference (fun q => C.lineReference s q (X q)) x (Y x) -
      C.lineReference s x (_root_.VectorField.mlieBracket (𝓡 2) X Y x))
  simp only [ContinuousLinearMap.sub_apply, map_sub]
  linear_combination hxy - hyx - hzbr

end KnotHolonomy.ContractRevision20261024.NativeCPDualCartan
