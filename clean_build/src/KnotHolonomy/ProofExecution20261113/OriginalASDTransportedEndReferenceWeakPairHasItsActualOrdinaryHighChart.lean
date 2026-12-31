import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDActualInhomogeneousWeakEquationEntersItsNormalizedRegularChart
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 800000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

open scoped Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart

universe u

section BasicHelpers

private abbrev E4 := Model 4
private abbrev Matrix4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private def conjugateCLM {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    (iso : F ≃ₗᵢ[ℝ] A) :
    (F →L[ℝ] F) →L[ℝ] (A →L[ℝ] A) :=
  ((ContinuousLinearMap.compL ℝ A F A) iso.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ A F F).flip iso.symm.toContinuousLinearMap)

private theorem conjugateCLM_apply {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    (iso : F ≃ₗᵢ[ℝ] A) (B : F →L[ℝ] F) (x : A) :
    conjugateCLM iso B x = iso (B (iso.symm x)) := rfl

private abbrev D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (dir i)

private abbrev primal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E4 → Matrix4) (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    (f : E4 → F) (x : E4) : F :=
  -(∑ i : Fin 4, ∑ j : Fin 4,
      (@Inv.inv Matrix4 Matrix.inv (g x)) i j • D i (D j f) x) +
    (∑ i : Fin 4, b i x (D i f x)) + c x (f x)

private theorem iso_deriv {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    (iso : F ≃ₗᵢ[ℝ] A) {f : E4 → F} {x : E4}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    D i (fun y => iso (f y)) x = iso (D i f x) :=
  congrArg (fun L : E4 →L[ℝ] A => L (dir i))
    (iso.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem primal_conjugates {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    (iso : F ≃ₗᵢ[ℝ] A) (g : E4 → Matrix4)
    (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    (f : E4 → F) {N : Set E4} (hN : IsOpen N) (hf : ContDiffOn ℝ ∞ f N) {x : E4} (hx : x ∈ N) :
    primal g (fun i y => conjugateCLM iso (b i y))
      (fun y => conjugateCLM iso (c y)) (fun y => iso (f y)) x =
        iso (primal g b c f x) := by
  have hD (i : Fin 4) (y : E4) (hy : y ∈ N) :
      D i (fun z => iso (f z)) y = iso (D i f y) :=
    iso_deriv iso ((hf.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)) i
  have hDD (i j : Fin 4) :
      D i (D j (fun y => iso (f y))) x = iso (D i (D j f) x) := by
    have he : D j (fun y => iso (f y)) =ᶠ[𝓝 x] (fun z => iso (D j f z)) :=
      Filter.mem_of_superset (hN.mem_nhds hx) (fun y hy => hD j y hy)
    have hs : ContDiffOn ℝ ∞ (D j f) N :=
      (hf.fderiv_of_isOpen hN (m := ∞) (by simp)).clm_apply contDiffOn_const
    change fderiv ℝ (D j (fun y => iso (f y))) x (dir i) = _
    rw [he.fderiv_eq]
    exact iso_deriv iso ((hs.contDiffAt (hN.mem_nhds hx)).differentiableAt (by simp)) i
  simp only [primal, hDD, hD _ _ hx, conjugateCLM_apply, iso.symm_apply_apply,
    map_add, map_neg, map_sum, map_smul]

private theorem primalGerm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E4 → Matrix4) (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    {f k : E4 → F} {x : E4} (h : f =ᶠ[𝓝 x] k) :
    primal g b c f x = primal g b c k x := by
  have hd (i : Fin 4) : D i f x = D i k x :=
    congrArg (fun l : E4 →L[ℝ] F => l (dir i)) h.fderiv_eq
  have hdd (i j : Fin 4) : D i (D j f) x = D i (D j k) x := by
    have he : D j f =ᶠ[𝓝 x] D j k :=
      (h.fderiv (𝕜 := ℝ)).fun_comp (fun l : E4 →L[ℝ] F => l (dir j))
    exact congrArg (fun l : E4 →L[ℝ] F => l (dir i)) he.fderiv_eq
  simp only [primal, hd, hdd, h.eq_of_nhds]

private theorem primal_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E4 → Matrix4) (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F) (x : E4) :
    primal g b c (fun _ => 0) x = 0 := by
  have hD (j : Fin 4) (y : E4) : D j (fun _ : E4 => (0 : F)) y = 0 := by
    change fderiv ℝ (fun _ : E4 => (0 : F)) y (dir j) = 0
    rw [fderiv_const_apply]
    rfl
  have hDfun (j : Fin 4) : D j (fun _ : E4 => (0 : F)) = fun _ => 0 := funext (hD j)
  simp only [primal, hDfun, hD, map_zero, smul_zero, Finset.sum_const_zero, neg_zero, add_zero]

private theorem measurable_indicator_of_isOpen_continuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set X} (hs : IsOpen s) {f : X → Y} [Zero Y] (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  apply measurable_of_isOpen
  intro B hB
  by_cases h0 : (0 : Y) ∈ B
  · have hEq : (s.indicator f) ⁻¹' B = (s ∩ f ⁻¹' B) ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, h0]
    rw [hEq]
    exact (hf.isOpen_inter_preimage hs hB).measurableSet.union hs.measurableSet.compl
  · have hEq : (s.indicator f) ⁻¹' B = s ∩ f ⁻¹' B := by
      ext x
      by_cases hx : x ∈ s
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, h0]
    rw [hEq]
    exact (hf.isOpen_inter_preimage hs hB).measurableSet

private theorem orthogonal_adjoint_props {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (M : F →L[ℝ] F) (hNorm : ∀ y : F, ‖M y‖ = ‖y‖) :
    (∀ y : F, ContinuousLinearMap.adjoint M (M y) = y) ∧
    (∀ y : F, M (ContinuousLinearMap.adjoint M y) = y) ∧
    Isometry (ContinuousLinearMap.adjoint M) := by
  let Miso : F →ₗᵢ[ℝ] F := { toLinearMap := M.toLinearMap, norm_map' := hNorm }
  have hLeft (y : F) : ContinuousLinearMap.adjoint M (M y) = y := by
    apply ext_inner_right ℝ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact Miso.inner_map_map y z
  have hSurj : Function.Surjective M :=
    LinearMap.injective_iff_surjective.mp Miso.injective
  have hRight (y : F) : M (ContinuousLinearMap.adjoint M y) = y := by
    obtain ⟨x, rfl⟩ := hSurj y
    rw [hLeft x]
  have hAdjNorm (y : F) : ‖ContinuousLinearMap.adjoint M y‖ = ‖y‖ := by
    rw [← hNorm (ContinuousLinearMap.adjoint M y), hRight y]
  have hIso : Isometry (ContinuousLinearMap.adjoint M) := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hAdjNorm (x - y)
  exact ⟨hLeft, hRight, hIso⟩

private def rankZeroHSIndex :
    Fin ASDDomains.coefficientDimension ≃
      TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0 where
  toFun j := (Fin.elim0, j)
  invFun k := k.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a, j⟩
    apply Prod.ext
    · funext t
      exact Fin.elim0 t
    · rfl

private def canonicalAdjointToW0 :
    ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0) :=
  (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ rankZeroHSIndex)

private theorem canonicalAdjointToW0_apply (y : ASDAdjoint.AdjointModel)
    (k : TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0) :
    canonicalAdjointToW0 y k =
      inner ℝ y (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel k.2) := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ rankZeroHSIndex)
      ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr y) k = _
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  change (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr y (rankZeroHSIndex.symm k) = _
  rw [OrthonormalBasis.repr_apply_apply]
  exact real_inner_comm y (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel k.2)

set_option linter.style.haveILetI false in
private theorem localReadout_eq_canonicalAdjointToW0
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
    (v : ASDAdjoint.CovariantTensor E 0) (z : E4) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q;
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q;
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)));
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
    AdjointTensorChartReadout.localReadout E J (p := 0) g a
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) v z =
    canonicalAdjointToW0
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt
        ℝ ((extChartAt (𝓡 4) a).symm z) (v ((extChartAt (𝓡 4) a).symm z) 0)) := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  apply PiLp.ext
  intro k
  rw [canonicalAdjointToW0_apply]
  have hView := AdjointTensorChartReadout.localReadout_full_value E J (p := 0) g a
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)
  have hEq := congrArg (fun f => f v z k) hView
  have hArg : (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a z (k.1 j)) = 0 :=
    Subsingleton.elim _ _
  simpa only [hArg, PiLp.toLp_apply] using hEq

private theorem scalarNativeDeltaCore_cast
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G)
    {A1 A2 : E.NativeConnection} (hA : A1 = A2)
    (D2 : ASDAdjoint.NativeAdjointConnection E J A2) :
    scalarNativeDeltaCore E J g A1 (hA.symm ▸ D2) = scalarNativeDeltaCore E J g A2 D2 := by
  subst hA
  rfl

set_option linter.style.haveILetI false in
private theorem localReadout_smul_fun
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
    (H : ASDAdjoint.CovariantTensor E 0) (φ : ASDGeometry.Complement G → ℝ) (z : E4) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q;
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q;
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)));
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
    AdjointTensorChartReadout.localReadout E J (p := 0) g a
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) (fun p => φ p • H p) z =
    φ ((extChartAt (𝓡 4) a).symm z) •
      AdjointTensorChartReadout.localReadout E J (p := 0) g a
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) H z := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  have hL := localReadout_eq_canonicalAdjointToW0 E J g a (fun p => φ p • H p) z
  have hR := localReadout_eq_canonicalAdjointToW0 E J g a H z
  rw [hL, hR]
  have hSmul : (φ ((extChartAt (𝓡 4) a).symm z) • H ((extChartAt (𝓡 4) a).symm z)) 0 =
      φ ((extChartAt (𝓡 4) a).symm z) • H ((extChartAt (𝓡 4) a).symm z) 0 := rfl
  rw [hSmul, map_smul, map_smul]

end BasicHelpers

section MainProof

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
private theorem adjoint_operator_vanishes_outside_compact
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let Dref := S.nativeAdjoint;
    let ad := ASDAdjoint.AdjointModel;
    S.GeometryConditions →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.weight →
    (∀ p : P, 0 < S.weight p) →
    (∀ a : P,
      @Measurable P (ad →L[ℝ] ad) (borel P) (borel (ad →L[ℝ] ad))
        (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    (∀ a : P,
      @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel (Model 4 →L[ℝ] Model 4))
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) q).symmL ℝ q))) →
    ∀ (Aref : ASDConfiguration.SmoothSU2Connection E), Aref.val.val = S.reference.val.val →
    ∀ (Kc : Set P) (v : ASDAdjoint.CovariantTensor E 0),
      IsCompact Kc →
      CovariantSobolev.SmoothTensor ad v →
      (∀ q : P, q ∉ Kc → v q = 0) →
      ∀ q : P, q ∉ Kc →
        S.weight q • scalarNativeDeltaCore E J g S.reference.val.val Dref
          (fun p => (S.weight p)⁻¹ • v p) q = 0 := by
  intro G P E J g Dref ad hGeom hφ hφpos hAdj hTan Aref hAref Kc v hKcComp hvSmooth hvZero q hqNotKc
  let DA : ASDAdjoint.NativeAdjointConnection E J Aref.val.val := hAref.symm ▸ Dref
  obtain ⟨Lq, Rq, Uhatq, hchart⟩ :=
    OriginalASDActualInhomogeneousWeakEquationEntersItsNormalizedRegularChart.the_same_original_scalar_solution_and_its_source_enter_the_actual_normalized_regular_chart
      S hGeom hφ hφpos hAdj hTan Aref DA q
  dsimp only at hchart
  obtain ⟨hOpenq, h0q, _, hInsideq, _, _, _, _, _,
    gramq, lowerq, zeroq, _, _, _, _, _, hOpq, _, _⟩ := hchart
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ p : P, NormedAddCommGroup (S.bundle.Fiber p) :=
    fun p => ASDSectors.FramedSU2Bundle.normedFiber S.bundle p
  letI : ∀ p : P, InnerProductSpace ℂ (S.bundle.Fiber p) :=
    fun p => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle p
  letI : ∀ p : P, NormedSpace ℝ (S.bundle.Fiber p) :=
    fun p => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle p
  letI : ∀ p : P, IsScalarTower ℝ ℂ (S.bundle.Fiber p) :=
    fun p => ASDSectors.FramedSU2Bundle.scalarTower S.bundle p
  letI : ∀ p : P, FiniteDimensional ℂ (S.bundle.Fiber p) :=
    fun p => ASDAdjoint.fiberFiniteDimensional S.bundle p
  letI : ∀ p : P, CompleteSpace (S.bundle.Fiber p) :=
    fun p => ASDAdjoint.fiberCompleteSpace S.bundle p
  letI : ∀ p : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  letI : ∀ p : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  letI : ∀ p : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  let cq := extChartAt (𝓡 4) q
  let coordq : E4 → E4 := fun x => cq q + Lq x
  let qMapq : E4 → P := fun x => cq.symm (coordq x)
  have hCoordqCont : Continuous coordq := continuous_const.add Lq.continuous
  have hUhatqTarget : Set.MapsTo coordq Uhatq cq.target :=
    fun x hx => (hInsideq (subset_closure hx)).1.1
  have hqMapqCont : ContinuousOn qMapq Uhatq :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) q).comp hCoordqCont.continuousOn hUhatqTarget
  have hqMapq0 : qMapq 0 = q := by
    change cq.symm (cq q + Lq 0) = q
    rw [map_zero, add_zero, cq.left_inv (mem_extChartAt_source (I := 𝓡 4) q)]
  have hComplOpen : IsOpen Kcᶜ := hKcComp.isClosed.isOpen_compl
  have hPreOpen : IsOpen (Uhatq ∩ qMapq ⁻¹' Kcᶜ) :=
    hqMapqCont.isOpen_inter_preimage hOpenq hComplOpen
  have h0InPre : (0 : E4) ∈ Uhatq ∩ qMapq ⁻¹' Kcᶜ := ⟨h0q, by simpa [hqMapq0] using hqNotKc⟩
  let read0q := AdjointTensorChartReadout.localReadout E J (p := 0) g q (stdOrthonormalBasis ℝ ad)
  have hZeroGerm : (fun y : E4 => Rq (read0q v (coordq y))) =ᶠ[𝓝 (0 : E4)] (fun _ => 0) := by
    filter_upwards [hPreOpen.mem_nhds h0InPre] with y hy
    have hvy : v (qMapq y) = 0 := hvZero (qMapq y) hy.2
    have hEq := localReadout_eq_canonicalAdjointToW0 E J g q v (coordq y)
    rw [hEq, show v (qMapq y) 0 = 0 by rw [hvy]; rfl, map_zero, map_zero, map_zero]
  have hOp0 := hOpq v hvSmooth 0 h0q
  have hLHS0 : primal gramq lowerq zeroq (fun y => Rq (read0q v (coordq y))) 0 = 0 :=
    (primalGerm gramq lowerq zeroq hZeroGerm).trans (primal_zero gramq lowerq zeroq 0)
  have hRHS0 : S.weight (qMapq 0) •
      Rq (read0q (scalarNativeDeltaCore E J g Aref.val.val DA (fun p => (S.weight p)⁻¹ • v p))
        (coordq 0)) = 0 := hOp0.symm.trans hLHS0
  have hCast := scalarNativeDeltaCore_cast E J g hAref Dref
  rw [hqMapq0, hCast] at hRHS0
  have hWpos : S.weight q ≠ 0 := (hφpos q).ne'
  have hRq0 := (smul_eq_zero.mp hRHS0).resolve_left hWpos
  have hRead0 : read0q (scalarNativeDeltaCore E J g S.reference.val.val Dref
      (fun p => (S.weight p)⁻¹ • v p)) (coordq 0) = 0 := by
    have := congrArg Rq.symm hRq0
    simpa only [LinearIsometryEquiv.symm_apply_apply, map_zero] using this
  have hEq0 := localReadout_eq_canonicalAdjointToW0 E J g q
    (scalarNativeDeltaCore E J g S.reference.val.val Dref (fun p => (S.weight p)⁻¹ • v p))
    (coordq 0)
  rw [hEq0] at hRead0
  have hTriv0 : (trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ
      (qMapq 0) (scalarNativeDeltaCore E J g S.reference.val.val Dref
        (fun p => (S.weight p)⁻¹ • v p) (qMapq 0) 0) = 0 := by
    have := congrArg canonicalAdjointToW0.symm hRead0
    simpa only [LinearIsometryEquiv.symm_apply_apply, map_zero] using this
  rw [hqMapq0] at hTriv0
  have hqBase : q ∈ (trivializationAt ad (ASDAdjoint.Fiber E) q).baseSet :=
    mem_baseSet_trivializationAt ad (ASDAdjoint.Fiber E) q
  have hFib0 : scalarNativeDeltaCore E J g S.reference.val.val Dref
      (fun p => (S.weight p)⁻¹ • v p) q 0 = 0 := by
    have h1 := congrArg ((trivializationAt ad (ASDAdjoint.Fiber E) q).symmL ℝ q) hTriv0
    rw [(trivializationAt ad (ASDAdjoint.Fiber E) q).symmL_continuousLinearMapAt hqBase] at h1
    exact h1.trans (map_zero _)
  apply ContinuousMultilinearMap.ext
  intro w
  have hw : w = 0 := Subsingleton.elim _ _
  rw [hw]
  simp only [smul_apply, zero_apply, hFib0, smul_zero]

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_transported_original_end_pair_has_the_regular_chart_and_the_exact_higher_return :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let val := fun (v : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (v q) : Z);
      let dref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
      let T := fun (v : Tensor) (q : P) =>
        S.weight q • dref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (U : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ q : P, q ∉ Kc → v q = 0;
      ∀ (e : Bool) (a : P) (Uend : Set P), IsOpen Uend → a ∈ Uend → Uend ⊆ region e →
        ∀ (Read : P → Z →L[ℝ] H),
          (∀ q ∈ region e, Isometry (Read q)) →
          (∀ q ∈ region e, ∀ v : Tensor,
            Read q (val v q) = I (originalActualAdjointEndCoefficient E e q (v q 0))) →
          ∀ (Aref : ASDConfiguration.SmoothSU2Connection E), Aref.val.val = S.reference.val.val →
          let V := Model 4;
          let Mat := Matrix (Fin 4) (Fin 4) ℝ;
          let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
          let c := extChartAt (𝓡 4) a;
          let U := AdjointTensorChartReadout.chartDomain E J a;
          let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a (stdOrthonormalBasis ℝ ad);
          let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
          let vol := (volume : Measure V);
          let box := {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
          let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
          let lith := (stdOrthonormalBasis ℝ ad).repr;
          let δ := fun (v : V → F) (i : Fin 4) (x : V) => fderiv ℝ v x (d i);
          let W := fun (O : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict O)) =>
            ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
              ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict O)) =
                  -(∫ x : V, inner ℝ (jets word x) (δ v i x) ∂(vol.restrict O));
          ∃ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Uhat : Set V),
            let coord := fun x : V => c a + L x;
            let qMap := fun x : V => c.symm (coord x);
            let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
            let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a (coord x);
            let phys := (vol.restrict Uhat).withDensity (fun x => ENNReal.ofReal (ρ x));
            let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
            IsOpen Uhat ∧ 0 ∈ Uhat ∧ IsCompact (closure Uhat) ∧
            closure Uhat ⊆ coord ⁻¹' U ∩ box ∧ IsOpen Ω ∧ Ω ⊆ Uend ∧
            ContDiffOn ℝ ∞ ρ Uhat ∧ (∀ x ∈ Uhat, 0 < ρ x) ∧
            Measure.map qMap phys = μ.restrict Ω ∧
            ∃ (gram : V → Mat) (lower : Fin 4 → V → ad →L[ℝ] ad)
              (zero : V → ad →L[ℝ] ad) (Dread : V → H →L[ℝ] ad),
              ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat, (gram x).PosDef) ∧ gram 0 = 1 ∧
              (∀ i, ContDiffOn ℝ ∞ (lower i) Uhat) ∧ ContDiffOn ℝ ∞ zero Uhat ∧
              (∀ x ∈ Uhat, Isometry (Dread x)) ∧
              (∀ v : H, @Measurable V ad (borel V) (borel ad) (Uhat.indicator (fun x => Dread x v))) ∧
              (∀ x ∈ Uhat, ∀ v : Tensor,
                Dread x (Read (qMap x) (val v (qMap x))) = R (read0 v (coord x))) ∧
              let Pstar := fun (v : V → ad) (x : V) =>
                -(∑ i : Fin 4, ∑ j : Fin 4,
                  ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
                    fderiv ℝ (fun y => fderiv ℝ v y (d j)) x (d i)) +
                (∑ i : Fin 4, lower i x (fderiv ℝ v x (d i))) + zero x (v x);
              (∀ v : Tensor, CovariantSobolev.SmoothTensor ad v → ∀ x ∈ Uhat,
                Pstar (fun y => R (read0 v (coord y))) x = R (read0 (T v) (coord x))) ∧
              ∃ (r η : ℝ), 0 < r ∧ 0 < η ∧ η < 1 ∧ Metric.closedBall 0 r ⊆ Uhat ∧
                let O := Metric.ball (0 : V) r;
                let B := Metric.ball (0 : V) (η*r);
                let flatO := vol.restrict O;
                let flatB := vol.restrict B;
                ∃ D : ℕ → ℝ, (∀ k, 0 < D k) ∧
                  ∀ (u f : Lp H 2 (μ.restrict Uend)),
                    (∀ v : Tensor, Test Uend v →
                      (∫ q : P, inner ℝ (u q) (Read q (val (T v) q)) ∂(μ.restrict Uend)) =
                        ∫ q : P, inner ℝ (f q) (Read q (val v q)) ∂(μ.restrict Uend)) →
                    ∃ uG fG : Lp ad 2 phys,
                      (fun x : V => uG x) =ᵐ[phys] (fun x => Dread x (u (qMap x))) ∧
                      (fun x : V => fG x) =ᵐ[phys] (fun x => Dread x (f (qMap x))) ∧
                      ‖uG‖^2 = ∫ q in Ω, ‖u q‖^2 ∂μ ∧ ‖fG‖^2 = ∫ q in Ω, ‖f q‖^2 ∂μ ∧
                      (∀ v : V → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Uhat →
                        (∫ x : V, inner ℝ (uG x) (Pstar v x) ∂phys) =
                          ∫ x : V, inner ℝ (fG x) (v x) ∂phys) ∧
                      ∀ (k : ℕ) (source : List (Fin 4) → Lp F 2 flatO),
                        (fun x : V => source [] x) =ᵐ[flatO] (fun x => lith (fG x)) → W O k source →
                        ∃ jets : List (Fin 4) → Lp F 2 flatB,
                          (fun x : V => jets [] x) =ᵐ[flatB] (fun x => lith (uG x)) ∧
                          W B (k+2) jets ∧
                          ∀ (m : ℕ) (i : Fin m → Fin 4), m ≤ k+2 →
                            ‖jets (List.ofFn i)‖ ≤ D k *
                              (‖uG‖ + ‖fG‖ + ∑ j : Fin (k+1), ∑ b : Fin j.val → Fin 4, ‖source (List.ofFn b)‖) := by
  classical
  intro K disk ν omega S G P E J g Dref μ ad endMap hGeom reducible hRegular
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    region readTime hOpenReg hRegion hTime Z H I Tensor val dref T Test
    e a Uend hUendOpen haUend hUendSub Read hReadIso hReadVal Aref hAref
    V Mat W0 c U read0 d vol box F lith δ W
  -- Step 1: Extract smooth positive weight and AGY52 normalized regular chart at a
  have hRegWeight :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom reducible hRegular
  have hWeightSmooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.weight := hRegWeight.2.1
  have hWeightPos : ∀ p : P, 0 < S.weight p := fun p => (hRegWeight.2.2.1 p).1
  let DA : ASDAdjoint.NativeAdjointConnection E J Aref.val.val := hAref.symm ▸ Dref
  obtain ⟨L, R52, Uhat0, hchart⟩ :=
    OriginalASDActualInhomogeneousWeakEquationEntersItsNormalizedRegularChart.the_same_original_scalar_solution_and_its_source_enter_the_actual_normalized_regular_chart
      S hGeom hWeightSmooth hWeightPos (fun b => (hFrames b).1) (fun b => (hFrames b).2.2.2) Aref DA a
  dsimp only at hchart
  obtain ⟨hOpen0, h0Uhat0, hCompact0, hInside0, hRhoS0, hRhoP0, _, _, hMap0,
    gram, lower52, zero52, hGramS0, hGramP0, hGram0, hLowS0, hZeroS0, hOp0, _, _⟩ := hchart
  let hAdNorm : NormedAddCommGroup ASDAdjoint.AdjointModel := inferInstance
  let hAdInner : InnerProductSpace ℝ ASDAdjoint.AdjointModel := inferInstance
  let hAdSpace : NormedSpace ℝ ASDAdjoint.AdjointModel := inferInstance
  let hAdComplete : CompleteSpace ASDAdjoint.AdjointModel := inferInstance
  let hAdFinDim : FiniteDimensional ℝ ASDAdjoint.AdjointModel := inferInstance
  let hHNorm : NormedAddCommGroup SU2HilbertTrace.HilbertSU2 := inferInstance
  let hHInner : InnerProductSpace ℝ SU2HilbertTrace.HilbertSU2 := inferInstance
  let hHSpace : NormedSpace ℝ SU2HilbertTrace.HilbertSU2 := inferInstance
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : NormedAddCommGroup ASDAdjoint.AdjointModel := hAdNorm
  letI : InnerProductSpace ℝ ASDAdjoint.AdjointModel := hAdInner
  letI : NormedSpace ℝ ASDAdjoint.AdjointModel := hAdSpace
  letI : CompleteSpace ASDAdjoint.AdjointModel := hAdComplete
  letI : FiniteDimensional ℝ ASDAdjoint.AdjointModel := hAdFinDim
  letI : NormedAddCommGroup SU2HilbertTrace.HilbertSU2 := hHNorm
  letI : InnerProductSpace ℝ SU2HilbertTrace.HilbertSU2 := hHInner
  letI : NormedSpace ℝ SU2HilbertTrace.HilbertSU2 := hHSpace
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  have hInvWeightSmooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : P => (S.weight p)⁻¹) :=
    hWeightSmooth.inv₀ (fun p => (hWeightPos p).ne')
  -- Step 2: Shrink Uhat0 into qMap⁻¹' Uend and verify chart geometry & restricted physical measure
  let coord : V → V := fun x => c a + L x
  let back : V → V := fun z => L.symm (z - c a)
  let qMap : V → P := fun x => c.symm (coord x)
  let jac : ℝ := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let ρ : V → ℝ := fun x => jac * AdjointCoordinateDensity.density G g a (coord x)
  have hCoordS : ContDiff ℝ ∞ coord := contDiff_const.add L.toContinuousLinearMap.contDiff
  have hBackS : ContDiff ℝ ∞ back :=
    L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hBack (x : V) : back (coord x) = x := by
    dsimp [back, coord]
    rw [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hCoord (z : V) : coord (back z) = z := by
    dsimp [back, coord]
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  let coordH : V ≃ₜ V :=
    { toEquiv := ⟨coord, back, hBack, hCoord⟩
      continuous_toFun := hCoordS.continuous
      continuous_invFun := hBackS.continuous }
  have hUhat0U : Set.MapsTo coord Uhat0 U := fun x hx => (hInside0 (subset_closure hx)).1
  have hUt : U ⊆ c.target := fun _ hx => hx.1
  have hqMapCont0 : ContinuousOn qMap Uhat0 :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).comp hCoordS.continuous.continuousOn
      (hUhat0U.mono_right hUt)
  let Uhat : Set V := Uhat0 ∩ qMap ⁻¹' Uend
  have hUhatSub0 : Uhat ⊆ Uhat0 := inter_subset_left
  have hUhatOpen : IsOpen Uhat := hqMapCont0.isOpen_inter_preimage hOpen0 hUendOpen
  have hqMap0 : qMap 0 = a := by
    change c.symm (c a + L 0) = a
    rw [map_zero, add_zero, c.left_inv (mem_extChartAt_source (I := 𝓡 4) a)]
  have h0Uhat : (0 : V) ∈ Uhat := ⟨h0Uhat0, by simpa only [mem_preimage, hqMap0] using haUend⟩
  have hUhatCompact : IsCompact (closure Uhat) :=
    hCompact0.of_isClosed_subset isClosed_closure (closure_mono hUhatSub0)
  have hUhatInside : closure Uhat ⊆ coord ⁻¹' U ∩ box :=
    (closure_mono hUhatSub0).trans hInside0
  let Ω0 : Set P := c.source ∩ c ⁻¹' (coord '' Uhat0)
  let Ω : Set P := c.source ∩ c ⁻¹' (coord '' Uhat)
  have hΩOpen : IsOpen Ω := isOpen_extChartAt_preimage' a (coordH.isOpenMap _ hUhatOpen)
  have hΩSubΩ0 : Ω ⊆ Ω0 := fun q hq => ⟨hq.1, Set.image_mono hUhatSub0 hq.2⟩
  have hΩSubUend : Ω ⊆ Uend := by
    rintro q ⟨hqSrc, x, hxUhat, hxEq⟩
    have hqx : qMap x = q := by
      change c.symm (coord x) = q
      rw [hxEq, c.left_inv hqSrc]
    rw [← hqx]
    exact hxUhat.2
  have hRhoS : ContDiffOn ℝ ∞ ρ Uhat := hRhoS0.mono hUhatSub0
  have hRhoP : ∀ x ∈ Uhat, 0 < ρ x := fun x hx => hRhoP0 x (hUhatSub0 hx)
  let phys0 : Measure V := (vol.restrict Uhat0).withDensity (fun x => ENNReal.ofReal (ρ x))
  let phys : Measure V := (vol.restrict Uhat).withDensity (fun x => ENNReal.ofReal (ρ x))
  have hMap0' : Measure.map qMap phys0 = μ.restrict Ω0 := hMap0
  have hqAM0 : AEMeasurable qMap phys0 :=
    (hqMapCont0.aemeasurable hOpen0.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hqAM : AEMeasurable qMap phys :=
    ((hqMapCont0.mono hUhatSub0).aemeasurable hUhatOpen.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hAEUhat0 : ∀ᵐ x ∂phys0, x ∈ Uhat0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hOpen0.measurableSet)
  have hAEUhat : ∀ᵐ x ∂phys, x ∈ Uhat :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hUhatOpen.measurableSet)
  have hPhysEqRestr : phys = phys0.restrict (qMap ⁻¹' Ω) := by
    have hPreEq : (qMap ⁻¹' Ω : Set V) =ᵐ[phys0] Uhat := by
      filter_upwards [hAEUhat0] with x hx0
      have hxT : coord x ∈ c.target := hUt (hUhat0U hx0)
      have hSrc : qMap x ∈ c.source := c.map_target hxT
      have hRight : c (qMap x) = coord x := c.right_inv hxT
      apply propext
      constructor
      · rintro ⟨_, y, hyUhat, hyEq⟩
        rw [hRight] at hyEq
        exact coordH.injective hyEq ▸ hyUhat
      · intro hxUhat
        exact ⟨hSrc, by simpa only [mem_preimage, hRight] using ⟨x, hxUhat, rfl⟩⟩
    rw [Measure.restrict_congr_set hPreEq]
    dsimp only [phys, phys0]
    rw [restrict_withDensity hUhatOpen.measurableSet, Measure.restrict_restrict_of_subset hUhatSub0]
  have hMap : Measure.map qMap phys = μ.restrict Ω := by
    rw [hPhysEqRestr, ← Measure.restrict_map_of_aemeasurable hqAM0 hΩOpen.measurableSet,
      hMap0', Measure.restrict_restrict_of_subset hΩSubΩ0]
  -- Step 3: Conjugate R52 / lower52 / zero52 into ad via canonical R := canonicalAdjointToW0.symm
  let R : W0 ≃ₗᵢ[ℝ] ad := canonicalAdjointToW0.symm
  let iso : _ ≃ₗᵢ[ℝ] ad := R52.symm.trans R
  have hisoR52 (w : W0) : iso (R52 w) = R w := by
    change R (R52.symm (R52 w)) = R w
    rw [R52.symm_apply_apply]
  let lower : Fin 4 → V → ad →L[ℝ] ad := fun i x => conjugateCLM iso (lower52 i x)
  let zero : V → ad →L[ℝ] ad := fun x => conjugateCLM iso (zero52 x)
  have hGramS : ContDiffOn ℝ ∞ gram Uhat := hGramS0.mono hUhatSub0
  have hGramP : ∀ x ∈ Uhat, (gram x).PosDef := fun x hx => hGramP0 x (hUhatSub0 hx)
  have hLowS (i : Fin 4) : ContDiffOn ℝ ∞ (lower i) Uhat :=
    (conjugateCLM iso).contDiff.comp_contDiffOn ((hLowS0 i).mono hUhatSub0)
  have hZeroS : ContDiffOn ℝ ∞ zero Uhat :=
    (conjugateCLM iso).contDiff.comp_contDiffOn (hZeroS0.mono hUhatSub0)
  let Pstar : (V → ad) → V → ad := primal gram lower zero
  have hOp (v : Tensor) (hvSmooth : CovariantSobolev.SmoothTensor ad v) (x : V) (hx : x ∈ Uhat) :
      Pstar (fun y => R (read0 v (coord y))) x = R (read0 (T v) (coord x)) := by
    have hReadS : ContDiffOn ℝ ∞ (read0 v) U :=
      AdjointTensorChartReadout.localReadout_smooth E J g a (stdOrthonormalBasis ℝ ad) v hvSmooth
    have hR52S : ContDiffOn ℝ ∞ (fun y => R52 (read0 v (coord y))) Uhat :=
      R52.toContinuousLinearMap.contDiff.comp_contDiffOn
        (hReadS.comp hCoordS.contDiffOn (hUhat0U.mono_left hUhatSub0))
    have hConj := primal_conjugates iso gram lower52 zero52 (fun y => R52 (read0 v (coord y)))
      hUhatOpen hR52S hx
    have hEqFun : (fun y => iso (R52 (read0 v (coord y)))) = (fun y => R (read0 v (coord y))) := by
      funext y
      exact hisoR52 _
    rw [hEqFun] at hConj
    change Pstar (fun y => R (read0 v (coord y))) x = _ at hConj
    have hOp0x : primal gram lower52 zero52 (fun y => R52 (read0 v (coord y))) x =
        S.weight (qMap x) • R52 (read0 (scalarNativeDeltaCore E J g Aref.val.val DA
          (fun p => (S.weight p)⁻¹ • v p)) (coord x)) :=
      hOp0 v hvSmooth x (hUhatSub0 hx)
    have hCast := scalarNativeDeltaCore_cast E J g hAref Dref
    have hSm := localReadout_smul_fun E J g a (dref (fun r => (S.weight r)⁻¹ • v r)) S.weight (coord x)
    rw [hConj, hOp0x, map_smul, hisoR52, hCast]
    change S.weight (qMap x) • R (read0 (dref (fun p => (S.weight p)⁻¹ • v p)) (coord x)) =
      R (read0 (fun p => S.weight p • dref (fun r => (S.weight r)⁻¹ • v r) p) (coord x))
    rw [hSm, map_smul]
  -- Step 4: Construct Dread : V → H →L[ℝ] ad and verify isometry, continuity/measurability, intertwining
  let ea := trivializationAt ad AdjV a
  let Dread : V → H →L[ℝ] ad := fun x =>
    (ContinuousLinearMap.adjoint (originalActualAdjointEndTransition E J e a (qMap x))).comp
      I.symm.toContinuousLinearMap
  have hqInReg (x : V) (hx : x ∈ Uhat) : qMap x ∈ region e := hUendSub hx.2
  have hqInEaBase (x : V) (hx : x ∈ Uhat) : qMap x ∈ ea.baseSet :=
    (hUhat0U (hUhatSub0 hx)).2
  have hqInEndBase (x : V) (hx : x ∈ Uhat) :
      (qMap x).val ∈ (if e = true then E.outer else E.inner).baseSet := by
    obtain ⟨z, hz, _, hzq⟩ := (hRegion e (qMap x)).mp (hqInReg x hx)
    rw [← hzq]
    let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
    cases e
    · exact E.inner_end ⟨ep, rfl⟩
    · exact E.outer_end ⟨ep, rfl⟩
  have hTransNorm (x : V) (hx : x ∈ Uhat) (y : ad) :
      ‖originalActualAdjointEndTransition E J e a (qMap x) y‖ = ‖y‖ := by
    rw [original_actual_adjoint_end_transition_full_value]
    obtain ⟨z, hz, _, hzq⟩ := (hRegion e (qMap x)).mp (hqInReg x hx)
    have hCoefNorm : ‖originalActualAdjointEndCoefficient E e (qMap x) (ea.symmL ℝ (qMap x) y)‖ =
        ‖ea.symmL ℝ (qMap x) y‖ := by
      generalize hq : qMap x = q at hzq ⊢
      subst hzq
      exact original_actual_adjoint_end_coefficient_norm E e z hz (ea.symmL ℝ _ y)
    rw [hCoefNorm]
    have hBase := hqInEaBase x hx
    have hInner := AdjointUnitaryFrame.trivialization_inner E J a (qMap x) hBase
      (ea.symmL ℝ (qMap x) y) (ea.symmL ℝ (qMap x) y)
    have hEval : ea.continuousLinearEquivAt ℝ (qMap x) hBase (ea.symmL ℝ (qMap x) y) = y := by
      rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq ea hBase]
      exact ea.continuousLinearMapAt_symmL hBase y
    have hL : inner ℝ y y = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
    have hR : inner ℝ (ea.symmL ℝ (qMap x) y) (ea.symmL ℝ (qMap x) y) = ‖ea.symmL ℝ (qMap x) y‖ ^ 2 :=
      real_inner_self_eq_norm_sq (ea.symmL ℝ (qMap x) y)
    rw [hEval, hL, hR] at hInner
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hInner).symm
  have hDreadIso (x : V) (hx : x ∈ Uhat) : Isometry (Dread x) := by
    have hAdjIso := (orthogonal_adjoint_props
      (originalActualAdjointEndTransition E J e a (qMap x)) (hTransNorm x hx)).2.2
    exact hAdjIso.comp I.symm.isometry
  have hDreadInner (x : V) (hx : x ∈ Uhat) (y1 y2 : H) :
      inner ℝ (Dread x y1) (Dread x y2) = inner ℝ y1 y2 := by
    have hN (y : H) : ‖Dread x y‖ = ‖y‖ := by
      have h := (hDreadIso x hx).dist_eq y 0
      simpa only [dist_zero_right, map_zero] using h
    exact ({ toLinearMap := (Dread x).toLinearMap, norm_map' := hN } : H →ₗᵢ[ℝ] ad).inner_map_map y1 y2
  have hDreadCont (vH : H) : ContinuousOn (fun x : V => Dread x vH) Uhat := by
    intro x hx
    have hSm := original_actual_adjoint_end_transition_smooth E J e a (qMap x)
      (hqInEaBase x hx) (hqInEndBase x hx)
    have hTrCont : ContinuousWithinAt
        (fun y : V => originalActualAdjointEndTransition E J e a (qMap y)) Uhat x :=
      hSm.continuousAt.comp_continuousWithinAt ((hqMapCont0.mono hUhatSub0) x hx)
    have hAdjCont : ContinuousWithinAt
        (fun y : V => ContinuousLinearMap.adjoint
          (originalActualAdjointEndTransition E J e a (qMap y))) Uhat x :=
      ContinuousLinearMap.adjoint.continuous.continuousAt.comp_continuousWithinAt hTrCont
    exact ((ContinuousLinearMap.apply ℝ ad (I.symm vH)).continuous.continuousAt).comp_continuousWithinAt
      hAdjCont
  have hDreadMeas (vH : H) :
      @Measurable V ad (borel V) (borel ad) (Uhat.indicator (fun x => Dread x vH)) := by
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    letI : MeasurableSpace ad := borel ad
    letI : BorelSpace ad := ⟨rfl⟩
    exact measurable_indicator_of_isOpen_continuousOn hUhatOpen (hDreadCont vH)
  have hDreadVal (x : V) (hx : x ∈ Uhat) (v : Tensor) :
      Dread x (Read (qMap x) (val v (qMap x))) = R (read0 v (coord x)) := by
    rw [hReadVal (qMap x) (hqInReg x hx) v]
    have hReadEq := localReadout_eq_canonicalAdjointToW0 E J g a v (coord x)
    change ContinuousLinearMap.adjoint (originalActualAdjointEndTransition E J e a (qMap x))
        (I.symm (I (originalActualAdjointEndCoefficient E e (qMap x) (v (qMap x) 0)))) =
      R (read0 v (coord x))
    rw [I.symm_apply_apply, hReadEq, canonicalAdjointToW0.symm_apply_apply]
    have hBase := hqInEaBase x hx
    have hTransEq : originalActualAdjointEndCoefficient E e (qMap x) (v (qMap x) 0) =
        originalActualAdjointEndTransition E J e a (qMap x)
          (ea.continuousLinearMapAt ℝ (qMap x) (v (qMap x) 0)) := by
      rw [original_actual_adjoint_end_transition_full_value,
        ea.symmL_continuousLinearMapAt hBase]
    rw [hTransEq]
    exact (orthogonal_adjoint_props
      (originalActualAdjointEndTransition E J e a (qMap x)) (hTransNorm x hx)).1 _
  -- Step 5: Apply AGY60 on Uhat at x₀ = 0 to obtain r, η, and uniform constants D k
  have h60 :=
    OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls.the_same_original_reference_pair_has_two_more_jet_orders_on_each_shrunken_physical_ball
      Uhat (0 : V) hUhatOpen h0Uhat gram lower zero ρ hGramS hGramP hLowS hZeroS hRhoS hRhoP
  obtain ⟨r, η, hrPos, hηPos, hηLt1, hBallSub, h60Radius⟩ := h60
  have h60AtR := h60Radius r hrPos le_rfl
  choose Dfn hDfnPos hDfnBound using h60AtR
  -- Present L, R, Uhat, gram, lower, zero, Dread, r, η, Dfn
  refine ⟨L, R, Uhat, hUhatOpen, h0Uhat, hUhatCompact, hUhatInside, hΩOpen, hΩSubUend,
    hRhoS, hRhoP, hMap,
    gram, lower, zero, Dread, hGramS, hGramP, hGram0, hLowS, hZeroS,
    hDreadIso, hDreadMeas, hDreadVal, hOp,
    r, η, hrPos, hηPos, hηLt1, hBallSub, Dfn, hDfnPos, ?_⟩
  -- Step 6: Pull back (u, f : Lp H 2 (μ.restrict Uend)) to (uG, fG : Lp ad 2 phys),
  --         transfer the weak equation, and apply hDfnBound
  intro u f hWeakUend
  let bH := (stdOrthonormalBasis ℝ ad).map I
  have hPullLp (w : Lp H 2 (μ.restrict Uend)) :
      ∃ wG : Lp ad 2 phys,
        (fun x : V => wG x) =ᵐ[phys] (fun x => Dread x (w (qMap x))) ∧
        ‖wG‖ ^ 2 = ∫ q in Ω, ‖w q‖ ^ 2 ∂μ := by
    have hwMemΩ : MemLp w 2 (μ.restrict Ω) :=
      (Lp.memLp w).mono_measure (Measure.restrict_mono hΩSubUend le_rfl)
    have hwMemMap : MemLp w 2 (Measure.map qMap phys) := hMap.symm ▸ hwMemΩ
    have hwCompMem : MemLp (w ∘ qMap) 2 phys := hwMemMap.comp_of_map hqAM
    have hDreadCompMeas : AEStronglyMeasurable (fun x : V => Dread x (w (qMap x))) phys := by
      have hTerm (j : Fin (Module.finrank ℝ ad)) :
          AEStronglyMeasurable
            (fun x : V => inner ℝ (bH j) (w (qMap x)) • Dread x (bH j)) phys := by
        have hCoord : AEStronglyMeasurable (fun x : V => inner ℝ (bH j) (w (qMap x))) phys :=
          (aestronglyMeasurable_const (b := bH j)).inner hwCompMem.aestronglyMeasurable
        have hVec : AEStronglyMeasurable (fun x : V => Dread x (bH j)) phys :=
          ((hDreadCont (bH j)).aestronglyMeasurable hUhatOpen.measurableSet).mono_ac
            (withDensity_absolutelyContinuous _ _)
        exact hCoord.smul hVec
      have hSum : AEStronglyMeasurable
          (fun x : V => ∑ j : Fin (Module.finrank ℝ ad),
            inner ℝ (bH j) (w (qMap x)) • Dread x (bH j)) phys :=
        (Finset.aestronglyMeasurable_sum Finset.univ (fun j _ => hTerm j)).congr
          (Filter.Eventually.of_forall (fun x => Finset.sum_apply x Finset.univ _))
      refine hSum.congr (Filter.Eventually.of_forall (fun x => ?_))
      calc
        ∑ j : Fin (Module.finrank ℝ ad), inner ℝ (bH j) (w (qMap x)) • Dread x (bH j)
            = Dread x (∑ j : Fin (Module.finrank ℝ ad), inner ℝ (bH j) (w (qMap x)) • bH j) := by
                rw [map_sum]
                apply Finset.sum_congr rfl
                intro j _
                rw [map_smul]
        _ = Dread x (w (qMap x)) := congrArg (Dread x) (bH.sum_repr' (w (qMap x)))
    have hNormAE : ∀ᵐ x ∂phys, ‖Dread x (w (qMap x))‖ = ‖(w ∘ qMap) x‖ := by
      filter_upwards [hAEUhat] with x hx
      have h := (hDreadIso x hx).dist_eq (w (qMap x)) 0
      rw [ContinuousLinearMap.map_zero (Dread x), dist_zero_right, dist_zero_right] at h
      exact h
    have hMemDread : MemLp (fun x : V => Dread x (w (qMap x))) 2 phys :=
      hwCompMem.congr_norm hDreadCompMeas (hNormAE.mono fun _ h => h.symm)
    let wG : Lp ad 2 phys := hMemDread.toLp (fun x => Dread x (w (qMap x)))
    have hwGAE : (fun x : V => wG x) =ᵐ[phys] (fun x => Dread x (w (qMap x))) :=
      hMemDread.coeFn_toLp
    have hNormSq : ‖wG‖ ^ 2 = ∫ q in Ω, ‖w q‖ ^ 2 ∂μ := by
      have hSqMeas : AEStronglyMeasurable (fun q : P => ‖w q‖ ^ 2) (μ.restrict Ω) :=
        (hwMemΩ.aestronglyMeasurable.norm).pow 2
      calc
        ‖wG‖ ^ 2 = inner ℝ wG wG := (real_inner_self_eq_norm_sq wG).symm
        _ = ∫ x, inner ℝ (wG x) (wG x) ∂phys := MeasureTheory.L2.inner_def wG wG
        _ = ∫ x, ‖wG x‖ ^ 2 ∂phys := by simp_rw [real_inner_self_eq_norm_sq]
        _ = ∫ x, ‖w (qMap x)‖ ^ 2 ∂phys := by
              apply integral_congr_ae
              filter_upwards [hwGAE, hNormAE] with x hx hnx
              rw [hx, hnx]
              rfl
        _ = ∫ q, ‖w q‖ ^ 2 ∂(Measure.map qMap phys) :=
              (integral_map hqAM (hMap.symm ▸ hSqMeas)).symm
        _ = ∫ q in Ω, ‖w q‖ ^ 2 ∂μ := by rw [hMap]
    exact ⟨wG, hwGAE, hNormSq⟩
  obtain ⟨uG, huGAE, huGNorm⟩ := hPullLp u
  obtain ⟨fG, hfGAE, hfGNorm⟩ := hPullLp f
  -- Transfer chart tests v : V → ad to compactly supported native tests Tv on Uend
  have hWeakChart : ∀ v : V → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Uhat →
      (∫ x : V, inner ℝ (uG x) (Pstar v x) ∂phys) = ∫ x : V, inner ℝ (fG x) (v x) ∂phys := by
    intro v hvSmooth _ hvSupp
    let test : V → W0 := fun z => R.symm (v (back z))
    have hTestSmooth : ContDiff ℝ ∞ test :=
      R.symm.toContinuousLinearMap.contDiff.comp (hvSmooth.comp hBackS)
    have hTestSupp : tsupport test ⊆ coord '' tsupport v := by
      apply closure_minimal
      · intro z hz
        have hfb : back z ∈ Function.support v := by
          intro hfv
          apply hz
          change R.symm (v (back z)) = 0
          rw [hfv]
          exact ContinuousLinearMap.map_zero R.symm.toContinuousLinearMap
        exact ⟨back z, subset_closure hfb, hCoord z⟩
      · exact coordH.isClosedMap _ (isClosed_tsupport v)
    have hTestC : tsupport test ⊆ coord '' Uhat := hTestSupp.trans (Set.image_mono hvSupp)
    let Q : Set V := coord '' closure Uhat
    have hQC : IsCompact Q := hUhatCompact.image hCoordS.continuous
    have hQU : Q ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hUhatInside hx).1
    have hTestQ : tsupport test ⊆ Q := hTestC.trans (Set.image_mono subset_closure)
    obtain ⟨Tv, _, hTvSmooth, hTvRead, hKcComp, hTvSupp, _⟩ :=
      OriginalASDRegularLocalFunctionRestoresItsActualCompactCores.the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores
        S hGeom a Q hQC hQU test hTestSmooth hTestQ
    let Kc : Set P := c.symm '' tsupport test
    have hKcSubΩ : Kc ⊆ Ω := by
      rintro _ ⟨z, hz, rfl⟩
      have hzC : z ∈ coord '' Uhat := hTestC hz
      have hzT : z ∈ c.target := hUt (hQU (hTestQ hz))
      exact ⟨c.map_target hzT, by simpa only [mem_preimage, c.right_inv hzT] using hzC⟩
    have hKcSubUend : Kc ⊆ Uend := hKcSubΩ.trans hΩSubUend
    have hTvZero (q : P) (hq : q ∉ Kc) : Tv q = 0 := by
      apply ContinuousMultilinearMap.ext
      intro w
      by_contra hne
      exact hq (hTvSupp (subset_closure ⟨w, hne⟩))
    have hTvTestUend : Test Uend Tv := ⟨hTvSmooth, Kc, hKcComp, hKcSubUend, hTvZero⟩
    have hTTvZero (q : P) (hq : q ∉ Kc) : T Tv q = 0 :=
      adjoint_operator_vanishes_outside_compact S hGeom hWeightSmooth hWeightPos
        (fun b => (hFrames b).1) (fun b => (hFrames b).2.2.2) Aref hAref Kc Tv
        hKcComp hTvSmooth hTvZero q hq
    have hTestEq : Set.EqOn (fun x : V => R (read0 Tv (coord x))) v Uhat := by
      intro x hx
      have hReadHere : read0 Tv (coord x) = test (coord x) :=
        hTvRead (hUhat0U (hUhatSub0 hx))
      change R (read0 Tv (coord x)) = v x
      rw [hReadHere]
      change R (R.symm (v (back (coord x)))) = v x
      rw [hBack, R.apply_symm_apply]
    have hPstarEq (x : V) (hx : x ∈ Uhat) : Pstar v x = R (read0 (T Tv) (coord x)) := by
      have he : (fun y : V => R (read0 Tv (coord y))) =ᶠ[𝓝 x] v :=
        Filter.mem_of_superset (hUhatOpen.mem_nhds hx) (fun _ hy => hTestEq hy)
      exact (primalGerm gram lower zero he.symm).trans (hOp Tv hTvSmooth x hx)
    -- Smoothness and AEStronglyMeasurable of Read · (val w ·) on Ω
    have hReadSmoothOnΩ (wT : Tensor) (hwTSmooth : CovariantSobolev.SmoothTensor ad wT) :
        AEStronglyMeasurable (fun q : P => Read q (val wT q)) (μ.restrict Ω) := by
      have hCont : ContinuousOn
          (fun q : P => I (originalActualAdjointEndCoefficient E e q (wT q 0))) Ω := by
        intro q hq
        have hqReg : q ∈ region e := hUendSub (hΩSubUend hq)
        have hEndBase : q.val ∈ (if e = true then E.outer else E.inner).baseSet := by
          obtain ⟨z, hz, _, hzq⟩ := (hRegion e q).mp hqReg
          rw [← hzq]
          let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
          cases e
          · exact E.inner_end ⟨ep, rfl⟩
          · exact E.outer_end ⟨ep, rfl⟩
        have hSec := original_smooth_scalar_tensor_section E J wT hwTSmooth
        have hSm := original_actual_local_smooth_adjoint_end_coefficient E J e
          (fun p => wT p 0) q hEndBase (hSec q)
        exact (I.continuous.continuousAt.comp hSm.continuousAt).continuousWithinAt
      refine (hCont.aestronglyMeasurable hΩOpen.measurableSet).congr ?_
      filter_upwards [ae_restrict_mem hΩOpen.measurableSet] with q hq
      exact (hReadVal q (hUendSub (hΩSubUend hq)) wT).symm
    have hTTvSmooth : CovariantSobolev.SmoothTensor ad (T Tv) := by
      have hwS : CovariantSobolev.SmoothTensor ad (fun p => (S.weight p)⁻¹ • Tv p) := by
        apply original_scalar_smooth_tensor_of_section E J
        intro p
        exact (hInvWeightSmooth p).smul_section (original_smooth_scalar_tensor_section E J Tv hTvSmooth p)
      have hdS : CovariantSobolev.SmoothTensor ad (dref (fun p => (S.weight p)⁻¹ • Tv p)) :=
        original_scalar_native_delta_core_smooth E J g S.reference.val.val Dref _ hwS
      apply original_scalar_smooth_tensor_of_section E J
      intro p
      exact (hWeightSmooth p).smul_section (original_smooth_scalar_tensor_section E J _ hdS p)
    have hValZero {wT : Tensor} {q : P} (hw0 : wT q = 0) : Read q (val wT q) = 0 := by
      have hv0 : val wT q = 0 := by
        apply norm_eq_zero.mp
        have hsq := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E)
          ad g q ASDDomains.coefficientBasis (CFCMetricReadout.originalMetricONB g q) (wT q)
        have hsq' : ‖val wT q‖ ^ 2 = 0 := by
          rw [Fintype.sum_unique] at hsq
          refine hsq.trans ?_
          rw [hw0]
          change ‖(0 : ASDAdjoint.Fiber E q)‖ ^ 2 = 0
          rw [norm_zero, zero_pow (by norm_num)]
        exact sq_eq_zero_iff.mp hsq'
      rw [hv0]
      exact ContinuousLinearMap.map_zero (Read q)
    have hRestrictIntegral (wL : Lp H 2 (μ.restrict Uend)) (wT : Tensor)
        (hwZero : ∀ q, q ∉ Kc → wT q = 0) :
        (∫ q : P, inner ℝ (wL q) (Read q (val wT q)) ∂(μ.restrict Ω)) =
          ∫ q : P, inner ℝ (wL q) (Read q (val wT q)) ∂(μ.restrict Uend) := by
      let integrand : P → ℝ := fun q => inner ℝ (wL q) (Read q (val wT q))
      have hIndEq : Ω.indicator integrand = integrand := by
        funext q
        by_cases hq : q ∈ Ω
        · exact Set.indicator_of_mem hq integrand
        · rw [Set.indicator_of_notMem hq]
          have hqNotKc : q ∉ Kc := fun h => hq (hKcSubΩ h)
          dsimp only [integrand]
          rw [hValZero (hwZero q hqNotKc), inner_zero_right]
      calc
        (∫ q : P, integrand q ∂(μ.restrict Ω))
            = ∫ q : P, integrand q ∂((μ.restrict Uend).restrict Ω) := by
                rw [Measure.restrict_restrict_of_subset hΩSubUend]
        _ = ∫ q : P, Ω.indicator integrand q ∂(μ.restrict Uend) :=
              (integral_indicator hΩOpen.measurableSet).symm
        _ = ∫ q : P, integrand q ∂(μ.restrict Uend) := by rw [hIndEq]
    have hLHSMeas : AEStronglyMeasurable
        (fun q : P => inner ℝ (u q) (Read q (val (T Tv) q))) (μ.restrict Ω) :=
      ((Lp.aestronglyMeasurable u).mono_measure (Measure.restrict_mono hΩSubUend le_rfl)).inner
        (hReadSmoothOnΩ (T Tv) hTTvSmooth)
    have hRHSMeas : AEStronglyMeasurable
        (fun q : P => inner ℝ (f q) (Read q (val Tv q))) (μ.restrict Ω) :=
      ((Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_mono hΩSubUend le_rfl)).inner
        (hReadSmoothOnΩ Tv hTvSmooth)
    calc
      (∫ x : V, inner ℝ (uG x) (Pstar v x) ∂phys)
          = ∫ x : V, inner ℝ (u (qMap x)) (Read (qMap x) (val (T Tv) (qMap x))) ∂phys := by
              apply integral_congr_ae
              filter_upwards [huGAE, hAEUhat] with x hux hx
              rw [hux, hPstarEq x hx, ← hDreadVal x hx (T Tv), hDreadInner x hx]
      _ = ∫ q : P, inner ℝ (u q) (Read q (val (T Tv) q)) ∂(Measure.map qMap phys) :=
            (integral_map hqAM (hMap.symm ▸ hLHSMeas)).symm
      _ = ∫ q : P, inner ℝ (u q) (Read q (val (T Tv) q)) ∂(μ.restrict Ω) := by rw [hMap]
      _ = ∫ q : P, inner ℝ (u q) (Read q (val (T Tv) q)) ∂(μ.restrict Uend) :=
            hRestrictIntegral u (T Tv) hTTvZero
      _ = ∫ q : P, inner ℝ (f q) (Read q (val Tv q)) ∂(μ.restrict Uend) :=
            hWeakUend Tv hTvTestUend
      _ = ∫ q : P, inner ℝ (f q) (Read q (val Tv q)) ∂(μ.restrict Ω) :=
            (hRestrictIntegral f Tv hTvZero).symm
      _ = ∫ q : P, inner ℝ (f q) (Read q (val Tv q)) ∂(Measure.map qMap phys) := by rw [hMap]
      _ = ∫ x : V, inner ℝ (f (qMap x)) (Read (qMap x) (val Tv (qMap x))) ∂phys :=
            integral_map hqAM (hMap.symm ▸ hRHSMeas)
      _ = ∫ x : V, inner ℝ (fG x) (v x) ∂phys := by
            apply integral_congr_ae
            filter_upwards [hfGAE, hAEUhat] with x hfx hx
            have htx : R (read0 Tv (coord x)) = v x := hTestEq hx
            rw [hfx, ← htx, ← hDreadVal x hx Tv, hDreadInner x hx]
  refine ⟨uG, fG, huGAE, hfGAE, huGNorm, hfGNorm, hWeakChart, ?_⟩
  intro k source hSource0 hSourceW
  obtain ⟨jets, hjets0, hjetsW, hjetsBound⟩ :=
    hDfnBound k uG fG hWeakChart source hSource0
      (fun word i hlen v hv => hSourceW word i hlen v hv.1 hv.2.1 hv.2.2)
  exact ⟨jets, hjets0,
    (fun word i hlen v h1 h2 h3 => hjetsW word i hlen v ⟨h1, h2, h3⟩), hjetsBound⟩

end MainProof

end KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart
