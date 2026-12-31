import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedNativeForcingHasItsSameOrdinaryAnchorWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
universe u

open scoped Matrix MatrixOrder

private abbrev Axis := Fin 4
private abbrev E4 := Model 4
private abbrev dir (i : Axis) : E4 := EuclideanSpace.single i (1 : ℝ)

private abbrev directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E4 → F) (i : Axis) (x : E4) : F := fderiv ℝ v x (dir i)

private abbrev ordered {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List Axis) (v : E4 → F) : E4 → F :=
  word.foldr (fun i g x => directional g i x) v

private abbrev Weak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O : Set E4) (k : ℕ) (jets : List Axis → Lp F 2 (volume.restrict O)) : Prop :=
  ∀ (word : List Axis) (i : Axis), word.length < k →
    ∀ v : E4 → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      (∫ x, inner ℝ (jets (i :: word) x) (v x) ∂(volume.restrict O)) =
        -(∫ x, inner ℝ (jets word x) (directional v i x) ∂(volume.restrict O))

private theorem iso_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (A : F ≃ₗᵢ[ℝ] F) {v : E4 → F} {x : E4}
    (hv : DifferentiableAt ℝ v x) (i : Axis) :
    directional (fun y => A (v y)) i x = A (directional v i x) :=
  congrArg (fun L : E4 →L[ℝ] F => L (dir i))
    (A.toContinuousLinearMap.hasFDerivAt.comp x hv.hasFDerivAt).fderiv

private theorem ordered_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E4} (hO : IsOpen O) {v : E4 → F} (hv : ContDiffOn ℝ ∞ v O)
    (word : List Axis) : ContDiffOn ℝ ∞ (ordered word v) O := by
  induction word with
  | nil => exact hv
  | cons i word ih =>
    exact (ih.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem ordered_iso {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (A : F ≃ₗᵢ[ℝ] F) {O : Set E4} (hO : IsOpen O) {v : E4 → F}
    (hv : ContDiffOn ℝ ∞ v O) (word : List Axis) :
    EqOn (ordered word (fun y => A (v y))) (fun y => A (ordered word v y)) O := by
  induction word with
  | nil => exact fun _ _ => rfl
  | cons i word ih =>
    intro x hx
    have hg : ordered word (fun y => A (v y)) =ᶠ[𝓝 x] fun y => A (ordered word v y) :=
      Filter.mem_of_superset (hO.mem_nhds hx) (fun y hy => ih hy)
    change fderiv ℝ (ordered word (fun y => A (v y))) x (dir i) = _
    rw [hg.fderiv_eq]
    exact iso_deriv A
      (((ordered_smooth hO hv word).contDiffAt (hO.mem_nhds hx)).differentiableAt
        (by simp)) i

private theorem compLpL_isometric {M F : Type*} [MeasurableSpace M] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (A : F ≃ₗᵢ[ℝ] F) (μ : Measure M) (u : Lp F 2 μ) :
    ‖A.toContinuousLinearMap.compLpL 2 μ u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [A.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ) u] with x hx
  rw [hx]
  exact A.norm_map _

private theorem weak_iso {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : F ≃ₗᵢ[ℝ] F) (O : Set E4) (k : ℕ)
    (jets lit : List Axis → Lp F 2 (volume.restrict O))
    (hLit : ∀ word, (fun x : E4 => lit word x) =ᵐ[volume.restrict O]
      fun x => A (jets word x)) :
    Weak O k lit ↔ Weak O k jets := by
  constructor
  · intro hw word i hi v hv hvc hvs
    let w : E4 → F := fun x => A (v x)
    have hws : ContDiff ℝ ∞ w := A.toContinuousLinearMap.contDiff.comp hv
    have hwc : HasCompactSupport w := hvc.comp_left (map_zero A)
    have hwt : tsupport w ⊆ O := (tsupport_comp_subset (map_zero A) v).trans hvs
    have hd (x : E4) : directional w i x = A (directional v i x) :=
      iso_deriv A (hv.differentiable (by simp) x) i
    have h1 : (∫ x, inner ℝ (lit (i :: word) x) (w x) ∂(volume.restrict O)) =
        ∫ x, inner ℝ (jets (i :: word) x) (v x) ∂(volume.restrict O) := by
      apply integral_congr_ae
      filter_upwards [hLit (i :: word)] with x hx
      rw [hx]
      exact A.inner_map_map _ _
    have h2 : (∫ x, inner ℝ (lit word x) (directional w i x) ∂(volume.restrict O)) =
        ∫ x, inner ℝ (jets word x) (directional v i x) ∂(volume.restrict O) := by
      apply integral_congr_ae
      filter_upwards [hLit word] with x hx
      rw [hx, hd]
      exact A.inner_map_map _ _
    rw [← h1, ← h2]
    exact hw word i hi w hws hwc hwt
  · intro hw word i hi v hv hvc hvs
    let w : E4 → F := fun x => A.symm (v x)
    have hws : ContDiff ℝ ∞ w := A.symm.toContinuousLinearMap.contDiff.comp hv
    have hwc : HasCompactSupport w := hvc.comp_left (map_zero A.symm)
    have hwt : tsupport w ⊆ O := (tsupport_comp_subset (map_zero A.symm) v).trans hvs
    have hd (x : E4) : directional w i x = A.symm (directional v i x) :=
      iso_deriv A.symm (hv.differentiable (by simp) x) i
    have h1 : (∫ x, inner ℝ (lit (i :: word) x) (v x) ∂(volume.restrict O)) =
        ∫ x, inner ℝ (jets (i :: word) x) (w x) ∂(volume.restrict O) := by
      apply integral_congr_ae
      filter_upwards [hLit (i :: word)] with x hx
      rw [hx]
      exact A.inner_map_eq_flip _ _
    have h2 : (∫ x, inner ℝ (lit word x) (directional v i x) ∂(volume.restrict O)) =
        ∫ x, inner ℝ (jets word x) (directional w i x) ∂(volume.restrict O) := by
      apply integral_congr_ae
      filter_upwards [hLit word] with x hx
      rw [hx, hd]
      exact A.inner_map_eq_flip _ _
    rw [h1, h2]
    exact hw word i hi w hws hwc hwt

private theorem ae_linear_read {M A B : Type*} [MeasurableSpace M]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {μ : Measure M} (C : M → A →L[ℝ] B) {v : M → A}
    (hv : AEStronglyMeasurable v μ)
    (hC : ∀ a : A, AEStronglyMeasurable (fun x => C x a) μ) :
    AEStronglyMeasurable (fun x => C x (v x)) μ := by
  classical
  let b := stdOrthonormalBasis ℝ A
  have hTerm (j : Fin (Module.finrank ℝ A)) :
      AEStronglyMeasurable (fun x => inner ℝ (b j) (v x) • C x (b j)) μ :=
    ((aestronglyMeasurable_const (b := b j)).inner hv).smul (hC _)
  have hSum : AEStronglyMeasurable (fun x => ∑ j, inner ℝ (b j) (v x) • C x (b j)) μ :=
    (Finset.aestronglyMeasurable_sum Finset.univ (fun j _ => hTerm j)).congr
      (Filter.Eventually.of_forall (fun x => Finset.sum_apply x Finset.univ _))
  refine hSum.congr (Filter.Eventually.of_forall fun x => ?_)
  calc
    (∑ j, inner ℝ (b j) (v x) • C x (b j)) =
        C x (∑ j, inner ℝ (b j) (v x) • b j) := by simp only [map_sum, map_smul]
    _ = C x (v x) := congrArg (C x) (b.sum_repr' (v x))


private theorem l2_energy {M F : Type*} [MeasurableSpace M] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure M} (v : Lp F 2 μ) :
    ‖v‖ ^ 2 = ∫ x : M, ‖v x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem physical_l2_read {M P Z F : Type*} [MeasurableSpace M] [MeasurableSpace P]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (flat phys : Measure M) (μ : Measure P) (target : Set P)
    {m : ℝ≥0∞} (hm : m ≠ ⊤) (hflat : flat ≤ m • phys) (hphys : phys ≪ flat)
    (r : M → P) (hr : MeasurePreserving r phys (μ.restrict target))
    (C : M → Z →L[ℝ] F) (hCnorm : ∀ᵐ x ∂phys, ∀ v, ‖C x v‖ = ‖v‖)
    (hCmeas : ∀ v : Lp Z 2 μ, AEStronglyMeasurable (fun x => C x (v (r x))) phys) :
    ∃ G : Lp Z 2 μ →L[ℝ] Lp F 2 flat,
      (∀ v : Lp Z 2 μ, (fun x => G v x) =ᵐ[phys] fun x => C x (v (r x))) ∧
      (∀ v : Lp Z 2 μ, ‖G v‖ ^ 2 ≤ m.toReal * (∫ p in target, ‖v p‖ ^ 2 ∂μ)) := by
  have hqmp : Measure.QuasiMeasurePreserving r phys μ :=
    ⟨hr.measurable, (hr.map_eq.le.trans Measure.restrict_le_self).absolutelyContinuous⟩
  let data (v : Lp Z 2 μ) : M → F := fun x => C x (v (r x))
  have hMem (v : Lp Z 2 μ) : MemLp (data v) 2 phys := by
    have hrv : MemLp (v : P → Z) 2 (μ.restrict target) :=
      (Lp.memLp v).mono_measure Measure.restrict_le_self
    have hcomp : MemLp ((v : P → Z) ∘ r) 2 phys :=
      (memLp_map_measure_iff (hr.map_eq.symm ▸ hrv.aestronglyMeasurable)
        hr.measurable.aemeasurable).mp (hr.map_eq.symm ▸ hrv)
    apply hcomp.congr_norm (hCmeas v)
    exact hCnorm.mono fun x hx => (hx (v (r x))).symm
  let raw (v : Lp Z 2 μ) : Lp F 2 phys := (hMem v).toLp (data v)
  have hRaw (v : Lp Z 2 μ) : (fun x => raw v x) =ᵐ[phys] data v := (hMem v).coeFn_toLp
  have hSqInt (v : Lp Z 2 μ) : Integrable (fun p => ‖v p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hTransport (v : Lp Z 2 μ) :
      (∫ x, ‖raw v x‖ ^ 2 ∂phys) = ∫ p in target, ‖v p‖ ^ 2 ∂μ := by
    calc
      (∫ x, ‖raw v x‖ ^ 2 ∂phys) = ∫ x, ‖v (r x)‖ ^ 2 ∂phys := by
        apply integral_congr_ae
        filter_upwards [hRaw v, hCnorm] with x hx hnx
        rw [hx, show ‖data v x‖ = ‖v (r x)‖ from hnx _]
      _ = ∫ p, ‖v p‖ ^ 2 ∂(Measure.map r phys) :=
        (integral_map hr.measurable.aemeasurable (hr.map_eq.symm ▸
          ((hSqInt v).mono_measure Measure.restrict_le_self).aestronglyMeasurable)).symm
      _ = _ := by rw [hr.map_eq]
  let lin : Lp Z 2 μ →ₗ[ℝ] Lp F 2 phys :=
    { toFun := raw
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [hRaw (v + w), hRaw v, hRaw w, Lp.coeFn_add (raw v) (raw w),
          hqmp.ae_eq_comp (Lp.coeFn_add v w)] with x ha hv hw hadd hab
        change (raw (v + w)) x = (raw v + raw w) x
        simp only [Function.comp_apply, Pi.add_apply] at hab
        rw [ha, hadd]
        change C x ((v + w) (r x)) = raw v x + raw w x
        rw [hab, map_add, hv, hw]
      map_smul' := by
        intro a v
        apply Lp.ext
        filter_upwards [hRaw (a • v), hRaw v, Lp.coeFn_smul a (raw v),
          hqmp.ae_eq_comp (Lp.coeFn_smul a v)] with x ha hv hs hs'
        change (raw (a • v)) x = (a • raw v) x
        simp only [Function.comp_apply, Pi.smul_apply] at hs'
        rw [ha, hs]
        change C x ((a • v) (r x)) = a • raw v x
        rw [hs', map_smul, hv] }
  have hbound (v : Lp Z 2 μ) : ‖raw v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [l2_energy, hTransport, l2_energy]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) (hSqInt v)
  let physRead := lin.mkContinuous 1 hbound
  let forget : Lp F 2 phys →L[ℝ] Lp F 2 flat := Lp.LpToLpOfMeasureLeSMul hm hflat
  let G := forget.comp physRead
  have hForget (v : Lp Z 2 μ) : (fun x => G v x) =ᵐ[flat] fun x => raw v x :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hm hflat (raw v)
  refine ⟨G, fun v => (hphys.ae_eq (hForget v)).trans (hRaw v), ?_⟩
  intro v
  have hInt : Integrable (fun x => ‖raw v x‖ ^ 2) phys :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  calc
    ‖G v‖ ^ 2 = ∫ x, ‖raw v x‖ ^ 2 ∂flat := by
      rw [l2_energy]
      exact integral_congr_ae ((hForget v).mono fun x h => congrArg (fun y : F => ‖y‖ ^ 2) h)
    _ ≤ ∫ x, ‖raw v x‖ ^ 2 ∂(m • phys) :=
      integral_mono_measure hflat (Eventually.of_forall fun _ => sq_nonneg _) (hInt.smul_measure hm)
    _ = m.toReal * (∫ p in target, ‖v p‖ ^ 2 ∂μ) := by
      rw [integral_smul_measure, hTransport]
      rfl


-- The fixed-rank tensor and measurability calculations follow the published AGY67 and AGY65 parents.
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

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
private theorem exists_constant_val_model_vector
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (x : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0),
      ∃ t : ASDAdjoint.AdjointModel,
        let v : ASDAdjoint.CovariantTensor E 0 := fun q =>
          ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q)
            ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q t);
        ∀ q : ASDGeometry.Complement G,
          CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
            ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (v q) = x := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g x
  let b := ASDDomains.coefficientBasis
  let M : Matrix (Fin ASDDomains.coefficientDimension) (Fin ASDDomains.coefficientDimension) ℝ :=
    CFC.sqrt (Matrix.gram ℝ b)
  have hG : (Matrix.gram ℝ b).PosDef := Matrix.posDef_gram_of_linearIndependent b.linearIndependent
  have hMunit : IsUnit M := (CFC.isUnit_sqrt_iff _ hG.posSemidef.nonneg).2 hG.isUnit
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hMunit
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMdet
  let vec : Fin ASDDomains.coefficientDimension → ℝ := M⁻¹.mulVec (fun j => x.ofLp (0, j))
  let t : ASDAdjoint.AdjointModel := b.equivFun.symm vec
  refine ⟨t, ?_⟩
  intro _v q
  apply PiLp.ext
  intro idx
  rw [CFCMetricReadout.originalTensorReadout_full_value]
  change ∑ j, CFC.sqrt (CovariantSobolev.fiberGram ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) b q) idx.2 j *
    b.repr (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q t)) j = x.ofLp idx
  rw [AdjointUnitaryFrame.fiberGram_eq_modelGram E J _ b q]
  have hCoord : CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) q
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q t) = t := by
    have hq := mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
    let L := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).continuousLinearEquivAt ℝ q hq
    have hsymm : (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q t = L.symm t :=
      (congrFun ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symm_continuousLinearEquivAt_eq
        (R := ℝ) hq) t).symm
    change L ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q t) = t
    rw [hsymm]
    exact L.apply_symm_apply t
  rw [hCoord]
  have hRepr (j : Fin ASDDomains.coefficientDimension) : b.repr t j = vec j := by
    simpa only [t, Module.Basis.equivFun_apply] using congrFun (b.equivFun.apply_symm_apply vec) j
  simp_rw [hRepr]
  have hMul : (∑ j, M idx.2 j * vec j) = x.ofLp (0, idx.2) := by
    change (M.mulVec (M⁻¹.mulVec (fun j => x.ofLp (0, j)))) idx.2 = x.ofLp (0, idx.2)
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  have hIdx : (0, idx.2) = idx := Prod.ext (Subsingleton.elim _ _) rfl
  exact hMul.trans (congrArg (fun a => x.ofLp a) hIdx)

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
private theorem read_apply_const_measurable_indicator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    let P := ASDGeometry.Complement G;
    letI : MeasurableSpace P := borel P;
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
    let H := SU2HilbertTrace.HilbertSU2;
    let I := AdjointModelIdentification.modelIdentification.val;
    let Adj := ASDAdjoint.AdjointModel;
    let AdjV := ASDAdjoint.Fiber E;
    let AdjMap := Adj →L[ℝ] Adj;
    let fixedAdj := fun a q : P =>
      ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Adj AdjV q).symmL ℝ q);
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a)) →
    ∀ (g : ASDGeometry.Metric G) (e : Bool) (region : Set P),
      IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ (Read : P → Z →L[ℝ] H),
        (∀ q ∈ region, ∀ v : ASDAdjoint.CovariantTensor E 0,
          Read q (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
            Adj g q ASDDomains.coefficientBasis (v q)) =
          I (originalActualAdjointEndCoefficient E e q (v q 0))) →
      ∀ x : Z,
        @Measurable P H (borel P) (borel H) (region.indicator (fun q => Read q x)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace ASDAdjoint.AdjointModel := borel _
  letI : BorelSpace ASDAdjoint.AdjointModel := ⟨rfl⟩
  letI : MeasurableSpace (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) := borel _
  letI : BorelSpace (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) := ⟨rfl⟩
  letI : MeasurableSpace SU2HilbertTrace.HilbertSU2 := borel _
  letI : BorelSpace SU2HilbertTrace.HilbertSU2 := ⟨rfl⟩
  intro Z H I Adj AdjV AdjMap fixedAdj hFixedAdj g e region hRegOpen hRegion Read hRead x
  obtain ⟨t, ht⟩ := exists_constant_val_model_vector E J g x
  let v : ASDAdjoint.CovariantTensor E 0 := fun p =>
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) p)
      ((trivializationAt Adj AdjV p).symmL ℝ p t)
  let U := CountableChartCover.patches (H := Model 4) (F := Adj) (V := AdjV)
  have hCover : ∀ q : P, ∃ n, q ∈ U n := CountableChartCover.patches_cover
  have hUmeas : ∀ n, MeasurableSet (U n) := CountableChartCover.patches_measurable
  let f : P → H := region.indicator (fun q => Read q x)
  have hLocal (n : ℕ) : CountableBorelPatch.LocalMeasurable (U n) f := by
    change Measurable (fun q : U n => f q.val)
    cases hc : CountableChartCover.centers (H := Model 4) (F := Adj) (V := AdjV) n with
    | none =>
      intro B _
      have hEmpty : (fun q : U n => f q.val) ⁻¹' B = ∅ := by
        ext q
        have hq := q.property
        simp [U, CountableChartCover.patches, hc] at hq
      rw [hEmpty]
      exact MeasurableSet.empty
    | some a =>
      let ea := trivializationAt Adj AdjV a
      have hBase (q : U n) : q.val ∈ ea.baseSet := by
        have hq : q.val ∈ (chartAt (Model 4) a).source ∩ ea.baseSet := by
          simpa only [U, CountableChartCover.patches, hc, CountableChartCover.neighborhood] using q.property
        exact hq.2
      let O : Set (U n) := {q : U n | q.val ∈ region}
      have hO : IsOpen O := hRegOpen.preimage continuous_subtype_val
      have hTransCont : ContinuousOn
          (fun q : U n => originalActualAdjointEndTransition E J e a q.val) O := by
        intro q hq
        have hEndBase : q.val.val ∈ (if e then E.outer else E.inner).baseSet := by
          obtain ⟨z, hz, _, hzq⟩ := (hRegion q.val).mp hq
          rw [← hzq]
          let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
          cases e
          · exact E.inner_end ⟨ep, rfl⟩
          · exact E.outer_end ⟨ep, rfl⟩
        have hSmooth := original_actual_adjoint_end_transition_smooth E J e a q.val (hBase q) hEndBase
        exact (hSmooth.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
      have hLmeas : Measurable (O.indicator (fun q : U n =>
          originalActualAdjointEndTransition E J e a q.val)) :=
        measurable_indicator_of_isOpen_continuousOn hO hTransCont
      have hFmeas : Measurable (fun q : U n => fixedAdj a q.val t) :=
        ((ContinuousLinearMap.apply ℝ Adj t).continuous.measurable).comp
          ((hFixedAdj a).comp measurable_subtype_coe)
      have hAppMeas : Measurable (fun q : U n =>
          I ((O.indicator (fun r : U n =>
            originalActualAdjointEndTransition E J e a r.val) q) (fixedAdj a q.val t))) :=
        I.continuous.measurable.comp
          ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Adj) (F := Adj)).continuous.measurable.comp
            (hLmeas.prodMk hFmeas))
      have hEq : (fun q : U n => f q.val) = fun q : U n =>
          I ((O.indicator (fun r : U n =>
            originalActualAdjointEndTransition E J e a r.val) q) (fixedAdj a q.val t)) := by
        funext q
        by_cases hq : q.val ∈ region
        · have hqO : q ∈ O := hq
          simp only [f, Set.indicator_of_mem hq, Set.indicator_of_mem hqO]
          rw [← ht q.val, hRead q.val hq v, original_actual_adjoint_end_transition_full_value]
          apply congrArg I
          apply congrArg (originalActualAdjointEndCoefficient E e q.val)
          change (trivializationAt Adj AdjV q.val).symmL ℝ q.val t =
            ea.symmL ℝ q.val (ea.continuousLinearMapAt ℝ q.val
              ((trivializationAt Adj AdjV q.val).symmL ℝ q.val t))
          rw [ea.symmL_continuousLinearMapAt (hBase q)]
        · have hqO : q ∉ O := hq
          simp only [f, Set.indicator_of_notMem hq, Set.indicator_of_notMem hqO,
            zero_apply, map_zero]
      rw [hEq]
      exact hAppMeas
  exact CountableBorelPatch.patch_measurable U hCover hUmeas (fun _ => f) hLocal


private theorem compact_density_comparison {W : Set (Model 4)} (hW : MeasurableSet W)
    (ρ : Model 4 → ℝ) (hm : Measurable ρ) (c : ℝ) (hc : 0 < c)
    (hLower : ∀ x ∈ W, c ≤ ρ x) :
    let μ := (volume : Measure (Model 4)).restrict W
    μ ≤ (ENNReal.ofReal c)⁻¹ • μ.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  intro μ
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hct : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : Measurable (fun x => ENNReal.ofReal (ρ x)) := hm.ennreal_ofReal
  rw [← MeasureTheory.withDensity_smul _ hmeas]
  convert MeasureTheory.withDensity_mono (μ := μ)
    (f := fun _ => (1 : ENNReal)) (g := fun x => (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (ρ x)) ?_ using 1
  · simp
  · filter_upwards [ae_restrict_mem hW] with x hx
    calc
      1 = (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c := (ENNReal.inv_mul_cancel hc0 hct).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hLower x hx)) bot_le


private theorem measurable_chart_piecewise
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set X} [DecidablePred (· ∈ s)] (hs : IsOpen s) {f : X → Y} (hf : ContinuousOn f s) (y₀ : Y) :
    Measurable (s.piecewise f (fun _ => y₀)) := by
  classical
  apply measurable_of_isOpen
  intro B hB
  by_cases hy : y₀ ∈ B
  · have hEq : (s.piecewise f (fun _ => y₀)) ⁻¹' B = (s ∩ f ⁻¹' B) ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s <;> simp [Set.piecewise, hx, hy]
    rw [hEq]
    exact (hf.isOpen_inter_preimage hs hB).measurableSet.union hs.measurableSet.compl
  · have hEq : (s.piecewise f (fun _ => y₀)) ⁻¹' B = s ∩ f ⁻¹' B := by
      ext x
      by_cases hx : x ∈ s <;> simp [Set.piecewise, hx, hy]
    rw [hEq]
    exact (hf.isOpen_inter_preimage hs hB).measurableSet


set_option linter.style.haveILetI false in
theorem the_translated_regular_end_has_the_literal_full_L2_read_and_its_same_ordered_weak_jets :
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
      ∀ (e : Bool) (a₀ : P) (Uend : Set P), IsOpen Uend → a₀ ∈ Uend → Uend ⊆ region e →
          let V := Model 4;
          let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
          let c := extChartAt (𝓡 4) a₀;
          let U := AdjointTensorChartReadout.chartDomain E J a₀;
          let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a₀ (stdOrthonormalBasis ℝ ad);
          let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
          let vol := (volume : Measure V);
          let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
          let lith := (stdOrthonormalBasis ℝ ad).repr;
          let δ := fun (v : V → F) (i : Fin 4) (x : V) => fderiv ℝ v x (d i);
          let W := fun (O : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict O)) =>
            ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
              ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict O)) =
                  -(∫ x : V, inner ℝ (jets word x) (δ v i x) ∂(vol.restrict O));
          ∀ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Uhat O : Set V),
            let coord := fun x : V => c a₀ + L x;
            let qMap := fun x : V => c.symm (coord x);
            let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
            let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
            let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
            let ΩO := c.source ∩ c ⁻¹' (coord '' O);
            let flat := vol.restrict O;
            let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
            IsOpen Uhat → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
            Uhat ⊆ coord ⁻¹' U → IsOpen Ω → Ω ⊆ Uend →
            ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
            Measure.map qMap phys = μ.restrict ΩO →
            let rankZeroIndex : Fin ASDDomains.coefficientDimension ≃
                TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0 :=
              { toFun := fun j => (Fin.elim0, j)
                invFun := Prod.snd
                left_inv := fun _ => rfl
                right_inv := by
                  intro x
                  apply Prod.ext
                  · exact Subsingleton.elim _ _
                  · rfl };
            let slotIso : F ≃ₗᵢ[ℝ] W0 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ rankZeroIndex;
            let restore : F ≃ₗᵢ[ℝ] F := (slotIso.trans (R.trans lith)).symm;
            let literal := fun (T : Tensor) (z : V) =>
              lith ((trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt
                ℝ (qMap z) (T (qMap z) 0));
            (∀ (O' : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict O')),
              ∃ litJets : List (Fin 4) → Lp F 2 (vol.restrict O'),
                (∀ word, (fun z : V => litJets word z) =ᵐ[vol.restrict O']
                  fun z => restore (jets word z)) ∧
                (∀ word, ‖litJets word‖ = ‖jets word‖) ∧
                (W O' k litJets ↔ W O' k jets)) ∧
            ∃ (M : ℝ) (D : ℕ → ℝ), 0 < M ∧ (∀ k, 0 < D k) ∧
            ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P)
              (Read : P → Z →L[ℝ] H) (Dread : V → H →L[ℝ] ad),
              let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
              f.source = region e → f.target = tail →
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
              (∀ q ∈ region e, ∀ v v' : TangentSpace (𝓡 4) q,
                g.tensor q v v' = g.tensor (f q)
                  (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v')) →
              (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                f (ASDGeometry.endPoint G e z hz) =
                  ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
                    (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
              (∀ q ∈ region e, Isometry (Read q)) →
              (∀ q ∈ region e, ∀ T : Tensor,
                Read q (val T q) = I (originalActualAdjointEndCoefficient E e q (T q 0))) →
              (∀ x ∈ Uhat, Isometry (Dread x)) →
              (∀ b : H, @Measurable V ad (borel V) (borel ad)
                (Uhat.indicator (fun x => Dread x b))) →
              (∀ x ∈ Uhat, ∀ T : Tensor,
                Dread x (Read (qMap x) (val T (qMap x))) = R (read0 T (coord x))) →
              let push : P → P := by classical exact (region e).piecewise f id;
              let target := {q : P | q ∈ tail ∧ f.symm q ∈ ΩO};
              MeasurePreserving push (μ.restrict ΩO) (μ.restrict target) →
              ∃ G₀ : Lp Z 2 μ →L[ℝ] Lp F 2 flat,
                (∀ h : Lp Z 2 μ, (fun z : V => G₀ h z) =ᵐ[phys]
                  fun z => restore (lith (Dread z (Read (f (qMap z)) (h (f (qMap z))))))) ∧
                (∀ h : Lp Z 2 μ, ‖G₀ h‖ ^ 2 ≤ M * (∫ q in target, ‖h q‖ ^ 2 ∂μ)) ∧
                (∀ (T : Tensor) (h : Lp Z 2 μ), (fun q => h q) =ᵐ[μ] val T →
                  (fun z : V => G₀ h z) =ᵐ[flat]
                    literal (originalActualAdjointTensorPullback E J e f T)) ∧
                ∀ (k : ℕ),
                  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 k;
                  let Jet := ASDDomains.JetSpace μ 0 k;
                  let Native := ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref 0 k;
                  let iter := fun (word : List (Fin 4)) (v : V → F) =>
                    word.foldr (fun i g x => δ g i x) v;
                  ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                    ∃ read : List (Fin 4) → X →L[ℝ] Lp F 2 flat,
                      (∀ x : X, read [] x = G₀ (x.val.ofLp 0)) ∧
                      (∀ word, word.length ≤ k → ∀ x : X, ‖read word x‖ ^ 2 ≤
                        D k * ∑ j : Fin (k+1), (∫ q in target, ‖x.val.ofLp j q‖ ^ 2 ∂μ)) ∧
                      (∀ (T : Core) (x : X),
                        x.val = ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 k T →
                        let θ := literal (originalActualAdjointTensorPullback E J e f T.val.val);
                        ContDiffOn ℝ ∞ θ O ∧ ∀ word, word.length ≤ k →
                          (fun z : V => read word x z) =ᵐ[flat] fun z => iter word θ z) ∧
                      ∀ x : X, W O k (fun word => read word x) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Dref μ ad endMap hGeom reducible hEnd Adj AdjV Tan AdjMap TanMap
    preferredAdj fixedAdj preferredTan fixedTan hFrames region readTime hRegionOpen hRegion hTime
    Z H I Tensor val e a₀ Uend hUend ha₀ hEndSub V W0 c U read0 d vol F lith _δ _W
    L R Uhat O coord qMap jac ρ Ω ΩO flat phys
    hUhat hO hCompact hClosure hCoordU hΩ hΩEnd hρ hρpos hMap rankZeroIndex slotIso restore literal
  let post : F →L[ℝ] F := restore.toContinuousLinearMap
  have hPost (m : Measure V) (u : Lp F 2 m) :
      (fun x : V => post.compLpL 2 m u x) =ᵐ[m] fun x => restore (u x) :=
    post.coeFn_compLpL (p := 2) (μ := m) u
  have hPostNorm (m : Measure V) (u : Lp F 2 m) :
      ‖post.compLpL 2 m u‖ = ‖u‖ := compLpL_isometric restore m u
  constructor
  · intro O' k jets
    let litJets (word : List Axis) := post.compLpL 2 (vol.restrict O') (jets word)
    have ha (word : List Axis) :
        (fun z : V => litJets word z) =ᵐ[vol.restrict O'] fun z => restore (jets word z) :=
      hPost (vol.restrict O') (jets word)
    exact ⟨litJets, ha, fun word => hPostNorm (vol.restrict O') (jets word),
      weak_iso restore O' k jets litJets ha⟩
  have hOU : O ⊆ Uhat := subset_closure.trans hClosure
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a₀
  have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hTargetChart : U ⊆ c.target := fun _ hx => hx.1
  have hqCont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a₀).comp hCoord.continuous.continuousOn
      (fun x hx => hTargetChart (hCoordU hx))
  have hqRegion (x : V) (hx : x ∈ Uhat) : qMap x ∈ region e := by
    have ht := hTargetChart (hCoordU hx)
    apply hEndSub
    apply hΩEnd
    exact ⟨c.map_target ht, x, hx, (c.right_inv ht).symm⟩
  have hmin : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ closure O, b ≤ ρ x := by
    by_cases hNonempty : (closure O).Nonempty
    · obtain ⟨x,hx,hxmin⟩ := hCompact.exists_isMinOn hNonempty (hρ.continuousOn.mono hClosure)
      exact ⟨ρ x,hρpos x (hClosure hx),hxmin⟩
    · exact ⟨1,zero_lt_one,fun x hx => False.elim (hNonempty ⟨x,hx⟩)⟩
  obtain ⟨b,hb,hLower⟩ := hmin
  let mRat : ENNReal := (ENNReal.ofReal b)⁻¹
  have hRat : mRat ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hb).ne'
  have hAEFlat : ∀ᵐ x ∂flat, x ∈ O := ae_restrict_mem hO.measurableSet
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  have hAEPhys : ∀ᵐ x ∂phys, x ∈ O := hPhysAC.ae_le hAEFlat
  let ρ₀ := O.piecewise ρ (fun _ => 0)
  have hρ₀ : Measurable ρ₀ := measurable_chart_piecewise hO (hρ.continuousOn.mono hOU) 0
  have hρEq : (fun x => ENNReal.ofReal (ρ₀ x)) =ᵐ[flat] (fun x => ENNReal.ofReal (ρ x)) :=
    hAEFlat.mono fun x hx => congrArg ENNReal.ofReal (Set.piecewise_eq_of_mem _ _ _ hx)
  have hFlatLe : flat ≤ mRat • phys := by
    have hp := compact_density_comparison hO.measurableSet ρ₀ hρ₀ b hb (fun x hx => by
      simpa only [ρ₀, Set.piecewise_eq_of_mem _ _ _ hx] using hLower x (subset_closure hx))
    change flat ≤ mRat • flat.withDensity (fun x => ENNReal.ofReal (ρ₀ x)) at hp
    rw [withDensity_congr_ae hρEq] at hp
    exact hp
  let qLocal := O.piecewise qMap (fun _ => a₀)
  have hqLocal : Measurable qLocal := measurable_chart_piecewise hO (hqCont.mono hOU) a₀
  have hqEq : qLocal =ᵐ[phys] qMap := hAEPhys.mono fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hqMP : MeasurePreserving qLocal phys (μ.restrict ΩO) :=
    ⟨hqLocal, (Measure.map_congr hqEq).trans hMap⟩
  have hFlatAC : flat ≪ phys := Measure.absolutelyContinuous_of_le_smul hFlatLe
  have hRatPos : 0 < mRat.toReal := by
    rw [show mRat = (ENNReal.ofReal b)⁻¹ from rfl, ENNReal.toReal_inv, ENNReal.toReal_ofReal hb.le]
    exact inv_pos.mpr hb
  have hLiteral (T : Tensor) (x : V) : restore (lith (R (read0 T (coord x)))) = literal T x := by
    change restore (lith (R (AdjointTensorChartReadout.localReadout E J (p := 0) g a₀
      (stdOrthonormalBasis ℝ ad) T (coord x)))) = _
    rw [localReadout_eq_canonicalAdjointToW0 E J g a₀ T (coord x)]
    change (slotIso.trans (R.trans lith)).symm ((slotIso.trans (R.trans lith)) (literal T x)) = _
    exact LinearIsometryEquiv.symm_apply_apply _ _
  have hHigher (k : ℕ) :=
    OriginalASDTransportedNativeForcingHasItsSameOrdinaryAnchorWeakJets.the_actual_transported_native_forcing_has_the_same_high_weak_jets_in_the_normalized_ordinary_anchor
      S hGeom reducible hEnd hFrames region readTime hRegionOpen hRegion hTime
      e a₀ Uend hUend ha₀ hEndSub L R Uhat O hUhat hO hCompact hClosure hCoordU hΩ hΩEnd
      hρ hρpos hMap k
  choose D hD hHigherJets using hHigher
  refine ⟨mRat.toReal, D, hRatPos, hD, ?_⟩
  intro a ha f Read Dread tail hSource hTarget hf hfi hMetric hForward hReadIso hReadVal
    hDreadIso hDreadMeas hDreadVal push target hPush
  have hFReg : MapsTo f (region e) (region e) :=
    fun q hq => (show f q ∈ tail from hTarget ▸ f.map_source (hSource.symm ▸ hq)).1
  let r : V → P := push ∘ qLocal
  have hMP : MeasurePreserving r phys (μ.restrict target) := hPush.comp hqMP
  have hQMP : Measure.QuasiMeasurePreserving r phys μ :=
    ⟨hMP.measurable, (hMP.map_eq.le.trans Measure.restrict_le_self).absolutelyContinuous⟩
  have hr (x : V) (hx : x ∈ O) : r x = f (qMap x) := by
    change push (qLocal x) = _
    rw [show qLocal x = qMap x from Set.piecewise_eq_of_mem _ _ _ hx]
    exact Set.piecewise_eq_of_mem _ _ _ (hqRegion x (hOU hx))
  have hrRegion (x : V) (hx : x ∈ O) : r x ∈ region e := by
    rw [hr x hx]
    exact hFReg (hqRegion x (hOU hx))
  let C (x : V) : Z →L[ℝ] F :=
    post.comp (lith.toContinuousLinearMap.comp ((Dread x).comp (Read (r x))))
  have hCnorm : ∀ᵐ x ∂phys, ∀ y, ‖C x y‖ = ‖y‖ := by
    filter_upwards [hAEPhys] with x hx
    intro y
    have hReadNorm : ‖Read (r x) y‖ = ‖y‖ := by
      simpa only [dist_eq_norm, map_zero, sub_zero] using (hReadIso (r x) (hrRegion x hx)).dist_eq y 0
    have hDNorm : ‖Dread x (Read (r x) y)‖ = ‖Read (r x) y‖ := by
      simpa only [dist_eq_norm, map_zero, sub_zero] using
        (hDreadIso x (hOU hx)).dist_eq (Read (r x) y) 0
    change ‖restore (lith (Dread x (Read (r x) y)))‖ = ‖y‖
    rw [restore.norm_map, lith.norm_map, hDNorm, hReadNorm]
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : MeasurableSpace ad := borel ad
  letI : BorelSpace ad := ⟨rfl⟩
  have hReadConst (y : Z) : AEStronglyMeasurable (fun x : V => Read (r x) y) phys := by
    have hm := read_apply_const_measurable_indicator E J (fun b => (hFrames b).2.1)
      g e (region e) (hRegionOpen e) (hRegion e) Read hReadVal y
    have hmr := (hm.comp hMP.measurable).aestronglyMeasurable (μ := phys)
    refine hmr.congr ?_
    filter_upwards [hAEPhys] with x hx
    exact Set.indicator_of_mem (hrRegion x hx) _
  have hDreadConst (y : H) : AEStronglyMeasurable (fun x : V => Dread x y) phys := by
    have hm : Measurable (Uhat.indicator (fun x : V => Dread x y)) := by
      rw [BorelSpace.measurable_eq (α := V)]
      exact hDreadMeas y
    refine (hm.aestronglyMeasurable (μ := phys)).congr ?_
    filter_upwards [hAEPhys] with x hx
    exact Set.indicator_of_mem (hOU hx) _
  have hCmeas (h : Lp Z 2 μ) : AEStronglyMeasurable (fun x => C x (h (r x))) phys := by
    have hh := (Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving hQMP
    have h1 := ae_linear_read (fun x : V => Read (r x)) hh hReadConst
    have h2 := ae_linear_read Dread h1 hDreadConst
    exact post.continuous.comp_aestronglyMeasurable (lith.continuous.comp_aestronglyMeasurable h2)
  obtain ⟨G₀, hG₀, hGnorm⟩ := physical_l2_read flat phys μ target hRat hFlatLe hPhysAC r hMP C hCnorm hCmeas
  have hGae (h : Lp Z 2 μ) : (fun z : V => G₀ h z) =ᵐ[phys]
      fun z => restore (lith (Dread z (Read (f (qMap z)) (h (f (qMap z)))))) := by
    filter_upwards [hG₀ h, hAEPhys] with x hx hOx
    change G₀ h x = restore (lith (Dread x (Read (r x) (h (r x))))) at hx
    simpa only [hr x hOx] using hx
  refine ⟨G₀, hGae, hGnorm, ?_, ?_⟩
  · intro T h hT
    apply hFlatAC.ae_eq
    filter_upwards [hGae h, hQMP.ae_eq_comp hT, hAEPhys] with x hEq hTx hx
    have hq := hqRegion x (hOU hx)
    have hiq : (originalActualAdjointEndCoefficientLinear E e (qMap x)).IsInvertible := by
      obtain ⟨z,hz,_,he⟩ := (hRegion e (qMap x)).mp hq
      exact he ▸ original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
    let shifted := originalActualAdjointTensorPullback E J e f T
    have hCoeff := original_actual_tensor_pullback_coefficient_at_vectors E J e f
      shifted T (qMap x) hiq rfl (0 : Fin 0 → TangentSpace (𝓡 4) (qMap x))
      (0 : Fin 0 → TangentSpace (𝓡 4) (f (qMap x))) (fun i => Fin.elim0 i)
    change h (r x) = val T (r x) at hTx
    rw [hr x hx] at hTx
    rw [hEq, hTx, ← hLiteral shifted x, ← hDreadVal x (hOU hx) shifted,
      hReadVal (qMap x) hq shifted, hReadVal (f (qMap x)) (hFReg hq) T, hCoeff]
  · intro k Core Jet Native _iter X hX
    obtain ⟨oldRead, hZero, hBound, hCore, hWeak⟩ :=
      hHigherJets k a ha f Read Dread hSource hTarget hf hfi hMetric hForward hReadIso hReadVal
        hDreadIso hDreadMeas hDreadVal hPush X hX
    let read (word : List Axis) : X →L[ℝ] Lp F 2 flat :=
      (post.compLpL 2 flat).comp (oldRead word)
    have hReadAE (word : List Axis) (x : X) :
        (fun z : V => read word x z) =ᵐ[flat] fun z => restore (oldRead word x z) :=
      hPost flat (oldRead word x)
    refine ⟨read, ?_, ?_, ?_, ?_⟩
    · intro x
      apply Lp.ext
      apply hFlatAC.ae_eq
      filter_upwards [hPhysAC.ae_eq (hReadAE [] x), hZero x, hGae (x.val.ofLp 0)] with z hr hz hg
      rw [hr, hz, hg]
    · intro word hw x
      change ‖post.compLpL 2 flat (oldRead word x)‖ ^ 2 ≤ _
      rw [hPostNorm]
      exact hBound word hw x
    · intro T x hT
      obtain ⟨hθ, hWords⟩ := hCore T x hT
      let oldθ (z : V) := lith (R (read0 (originalActualAdjointTensorPullback E J e f T.val.val) (coord z)))
      have hShiftEq : literal (originalActualAdjointTensorPullback E J e f T.val.val) =
          fun z => restore (oldθ z) := funext fun z => (hLiteral _ z).symm
      dsimp only
      rw [hShiftEq]
      refine ⟨post.contDiff.comp_contDiffOn hθ, ?_⟩
      intro word hw
      filter_upwards [hReadAE word x, hWords word hw, hAEFlat] with z h1 h2 hz
      rw [h1, h2]
      exact (ordered_iso restore hO hθ word hz).symm
    · intro x
      exact (weak_iso restore O k (fun word => oldRead word x) (fun word => read word x)
        (fun word => hReadAE word x)).mpr (hWeak x)

end KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
