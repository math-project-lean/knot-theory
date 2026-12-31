import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Z := Model 4;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let D := S.metricData;
  S.GeometryConditions →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let B := ASDGeometry.baseCoordinates;
    let N := ASDGeometry.normalProjection;
    let J : Model 2 → Model 2 := fun x => WithLp.toLp 2 (fun (i : Fin 2) => if i = 0 then -x 1 else x 0);
    let shear := fun z u : Z =>
      N u + (D.normalConnections s (B z) (B u) / (ν : ℝ)) • J (N z);
    let b := D.surfaceMetrics s;
    let coverMetric := fun z u v : Z =>
      b.tensor (B z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (B z)).symm (B u))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (B z)).symm (B v)) +
        inner ℝ (shear z u) (shear z v);
    let gram := fun z => (fun i j => coverMetric z (d i) (d j) : Matrix (Fin 4) (Fin 4) ℝ);
    let axis := {z : Z | N z = 0};
    let ρ := fun z => Real.sqrt (Matrix.det (gram z));
    U₀ = U \ axis ∧ closure U₀ = closure U ∧
    (∀ u v, ContDiff ℝ ∞ (fun z => coverMetric z u v)) ∧
    (∀ (z u : Z), u ≠ 0 → 0 < coverMetric z u u) ∧
    (∀ (z : U₀) (u v : Z),
      D.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
        (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v) =
          coverMetric z.val u v) ∧
    ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧
    (∀ (k : ℤ) (z : Z), ρ (ASDAdjoint.deckCoordinates ν k z) = ρ z) ∧
    (∀ (Q : Set Z), IsCompact Q → ∃ l h : ℝ, 0 < l ∧ 0 < h ∧
      (∀ z ∈ Q, l ≤ ρ z ∧ ρ z ≤ h) ∧
      ENNReal.ofReal l • (volume : Measure Z).restrict Q ≤
        ((volume : Measure Z).restrict Q).withDensity (fun z => ENNReal.ofReal (ρ z)) ∧
      ((volume : Measure Z).restrict Q).withDensity (fun z => ENNReal.ofReal (ρ z)) ≤
        ENNReal.ofReal h • (volume : Measure Z).restrict Q) ∧
    ∀ (W : Set Z), ((volume : Measure Z).restrict W).withDensity
      (fun z => ENNReal.ofReal (ρ z)) axis = 0


open scoped Matrix
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private abbrev E4 := Model 4
private abbrev E2 := Model 2
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev B0 := ASDGeometry.baseCoordinates
private abbrev N0 := ASDGeometry.normalProjection
private abbrev d4 (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev d2 (i : Fin 2) : E2 := EuclideanSpace.single i (1 : ℝ)
private abbrev split : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

@[simp] private theorem split_left_zero : split (Sum.inl 0) = 0 := rfl
@[simp] private theorem split_left_one : split (Sum.inl 1) = 1 := rfl
@[simp] private theorem split_right_zero : split (Sum.inr 0) = 2 := rfl
@[simp] private theorem split_right_one : split (Sum.inr 1) = 3 := rfl

private theorem base_left (i : Fin 2) : B0 (d4 (split (Sum.inl i))) = d2 i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [ASDGeometry.baseCoordinates, EuclideanSpace.basisFun_apply]

private theorem base_right (i : Fin 2) : B0 (d4 (split (Sum.inr i))) = 0 := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [ASDGeometry.baseCoordinates, EuclideanSpace.basisFun_apply]

private theorem normal_right (i : Fin 2) : N0 (d4 (split (Sum.inr i))) = d2 i := by
  rw [original_normal_projection_coordinates]
  fin_cases i <;> ext j <;> fin_cases j <;> simp

private theorem quarter_turn_value (x : E2) :
    quarterTurn x = WithLp.toLp 2 (fun (i : Fin 2) => if i = 0 then -x 1 else x 0) := by
  rw [quarterTurn_apply]
  ext i
  fin_cases i <;> simp

private def coverGram (ν : ℕ) (b : SmoothMetric (n := 2) E2)
    (a : E2 → E2 →L[ℝ] ℝ) (z : E4) : Mat4 :=
  fun i j => originalFullAxisConePairing ν b a z (d4 i) (d4 j)

private def baseGram (b : SmoothMetric (n := 2) E2) (x : E2) : Mat2 :=
  fun i j => b.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d2 i))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d2 j))

private theorem block_determinant (T A : Mat2) :
    Matrix.det (Matrix.fromBlocks (T + Aᵀ * A) Aᵀ A (1 : Mat2)) = Matrix.det T := by
  let S := Matrix.fromBlocks (1 : Mat2) (0 : Mat2) A (1 : Mat2)
  let D := Matrix.fromBlocks T (0 : Mat2) (0 : Mat2) (1 : Mat2)
  have hprod : Sᵀ * D * S = Matrix.fromBlocks (T + Aᵀ * A) Aᵀ A (1 : Mat2) := by
    simp [S,D,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply]
  have hS : Matrix.det S = 1 := by simp [S]
  have hD : Matrix.det D = Matrix.det T := by simp [D]
  rw [← hprod,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hS,hD,one_mul,mul_one]

private theorem coverGram_reindexed (ν : ℕ) (b : SmoothMetric (n := 2) E2)
    (a : E2 → E2 →L[ℝ] ℝ) (z : E4) :
    let T := baseGram b (B0 z);
    let A : Mat2 := fun i j => originalCoverNormalShear ν a z (d4 (split (Sum.inl j))) i;
    Matrix.reindex split.symm split.symm (coverGram ν b a z) =
      Matrix.fromBlocks (T + Aᵀ * A) Aᵀ A (1 : Mat2) := by
  intro T A
  let L (i : Fin 2) := originalCoverNormalShear ν a z (d4 (split (Sum.inl i)))
  have hRight (i : Fin 2) : originalCoverNormalShear ν a z (d4 (split (Sum.inr i))) = d2 i := by
    simp [originalCoverNormalShear,base_right,normal_right]
  have hLeft (i j : Fin 2) : inner ℝ (L i) (L j) = (Aᵀ * A) i j := by
    simp [inner_coordinates,Matrix.mul_apply,Fin.sum_univ_two,A,L]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change originalFullAxisConePairing ν b a z (d4 (split (Sum.inl i))) (d4 (split (Sum.inl j))) =
        (T + Aᵀ * A) i j
      simp only [originalFullAxisConePairing,base_left]
      exact congrArg (T i j + ·) (hLeft i j)
    | inr j =>
      change originalFullAxisConePairing ν b a z (d4 (split (Sum.inl i))) (d4 (split (Sum.inr j))) =
        Aᵀ i j
      simp [originalFullAxisConePairing,base_right,hRight,EuclideanSpace.inner_single_right,A]
  | inr i =>
    cases j with
    | inl j =>
      change originalFullAxisConePairing ν b a z (d4 (split (Sum.inr i))) (d4 (split (Sum.inl j))) =
        A i j
      simp [originalFullAxisConePairing,base_right,hRight,EuclideanSpace.inner_single_left,A]
    | inr j =>
      change originalFullAxisConePairing ν b a z (d4 (split (Sum.inr i))) (d4 (split (Sum.inr j))) =
        (1 : Mat2) i j
      simp [originalFullAxisConePairing,base_right,hRight,EuclideanSpace.inner_single_left,
        Matrix.one_apply,PiLp.single_apply]

private theorem coverGram_det (ν : ℕ) (b : SmoothMetric (n := 2) E2)
    (a : E2 → E2 →L[ℝ] ℝ) (z : E4) :
    Matrix.det (coverGram ν b a z) = Matrix.det (baseGram b (B0 z)) := by
  calc
    _ = Matrix.det (Matrix.reindex split.symm split.symm (coverGram ν b a z)) :=
      (Matrix.det_reindex_self _ _).symm
    _ = _ := (congrArg Matrix.det (coverGram_reindexed ν b a z)).trans (block_determinant _ _)

private theorem base_deck (ν : ℕ) (k : ℤ) (z : E4) :
    B0 (ASDAdjoint.deckCoordinates ν k z) = B0 z := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.baseCoordinates,ASDAdjoint.deckCoordinates,ASDGeometry.tangentialProjection,
      ASDGeometry.normalInclusion,EuclideanSpace.inner_single_left]

private theorem model_tangentFrame_value (z : E4) (i : Fin 4) :
    CovariantSobolev.tangentFrame z i = (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (d4 i) := by
  apply (CovariantSobolev.tangentCoordinates z).injective
  rw [CovariantSobolev.tangentFrame,ContinuousLinearEquiv.apply_symm_apply,EuclideanSpace.basisFun_apply]
  change d4 i = (trivializationAt E4 (TangentSpace (𝓡 4)) z
    ⟨z,(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (d4 i)⟩).2
  simpa only [trivializationAt_model_space_apply] using (original_model_tangent_from 4 z (d4 i)).symm

private theorem coverGram_pos (ν : ℕ) (b : SmoothMetric (n := 2) E2)
    (a : E2 → E2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) (z : E4) :
    0 < Matrix.det (coverGram ν b a z) := by
  let gc := originalFullAxisCoverMetric ν b a ha
  have he : CovariantSobolev.metricGram gc z = coverGram ν b a z := by
    ext i j
    change originalFullAxisCoverTensor ν b a z (CovariantSobolev.tangentFrame z i)
      (CovariantSobolev.tangentFrame z j) =
        originalFullAxisConePairing ν b a z (d4 i) (d4 j)
    rw [model_tangentFrame_value z i,model_tangentFrame_value z j,
      original_full_axis_cover_tensor_value,ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [← he]
  exact (CFCMetricReadout.metricGram_posDef gc z).det_pos

private theorem determinant_smooth {A : E4 → Mat4}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) :
    ContDiff ℝ ∞ (fun x => Matrix.det (A x)) := by
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  exact hA (σ i) i

private theorem compact_density_bounds (ρ : E4 → ℝ) (hρ : Continuous ρ) (hpos : ∀ z, 0 < ρ z)
    (Q : Set E4) (hQ : IsCompact Q) :
    ∃ l h : ℝ, 0 < l ∧ 0 < h ∧ (∀ z ∈ Q, l ≤ ρ z ∧ ρ z ≤ h) ∧
      ENNReal.ofReal l • (volume : Measure E4).restrict Q ≤
        ((volume : Measure E4).restrict Q).withDensity (fun z => ENNReal.ofReal (ρ z)) ∧
      ((volume : Measure E4).restrict Q).withDensity (fun z => ENNReal.ofReal (ρ z)) ≤
        ENNReal.ofReal h • (volume : Measure E4).restrict Q := by
  by_cases hne : Q.Nonempty
  · obtain ⟨l,_,hl⟩ := hQ.exists_isMinOn hne hρ.continuousOn
    obtain ⟨h,_,hh⟩ := hQ.exists_isMaxOn hne hρ.continuousOn
    refine ⟨ρ l,ρ h,hpos l,hpos h,fun z hz => ⟨hl hz,hh hz⟩,?_,?_⟩
    · rw [← withDensity_const]
      exact withDensity_mono ((ae_restrict_mem hQ.measurableSet).mono
        (fun z hz => ENNReal.ofReal_le_ofReal (hl hz)))
    · rw [← withDensity_const]
      exact withDensity_mono ((ae_restrict_mem hQ.measurableSet).mono
        (fun z hz => ENNReal.ofReal_le_ofReal (hh hz)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨1,1,zero_lt_one,zero_lt_one,by simp⟩

private theorem normal_axis_volume_zero :
    (volume : Measure E4) {z | N0 z = 0} = 0 := by
  let V := LinearMap.ker N0.toLinearMap
  have hp : V ≠ ⊤ := by
    intro h
    have he : d4 2 ∈ V := h.symm ▸ Submodule.mem_top
    have hz : N0 (d4 2) = 0 := he
    have hz2 := ((original_normal_projection_zero_iff (d4 2)).mp hz).1
    simp at hz2
  exact Measure.addHaar_submodule volume V hp

private theorem weighted_normal_axis_zero (ρ : E4 → ℝ) (W : Set E4) :
    ((volume : Measure E4).restrict W).withDensity
      (fun z => ENNReal.ofReal (ρ z)) {z | N0 z = 0} = 0 := by
  have hRestr : ((volume : Measure E4).restrict W) {z | N0 z = 0} = 0 := by
    have hle : (volume : Measure E4).restrict W ≤ volume := Measure.restrict_le_self
    exact le_antisymm ((Measure.le_iff'.mp hle _).trans_eq normal_axis_volume_zero) bot_le
  exact withDensity_absolutelyContinuous _ _ hRestr

set_option linter.style.haveILetI false in
theorem the_same_original_normal_cover_metric_extends_with_its_positive_physical_density :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro Z d D hGeom s C U U₀ B N J shear b coverMetric gram axis ρ
  let a := D.normalConnections s
  have hMetric := hGeom.metric
  have ha : ContDiff ℝ ∞ a := hMetric.2.1.2.1 s
  have hShear (z v : Z) : shear z v = originalCoverNormalShear ν a z v := by
    change N0 v + (a (B0 z) (B0 v) / (ν : ℝ)) • J (N0 z) = _
    have hJ (x : E2) : J x = quarterTurn x := (quarter_turn_value x).symm
    rw [hJ,originalCoverNormalShear,div_eq_mul_inv,mul_comm (a (B0 z) (B0 v))]
  have hPair (z u v : Z) : coverMetric z u v = originalFullAxisConePairing ν b a z u v := by
    change _ + inner ℝ (shear z u) (shear z v) = _
    rw [hShear z u,hShear z v,originalFullAxisConePairing]
  have hGram (z : Z) : gram z = coverGram ν b a z := by
    ext i j
    exact hPair z (d i) (d j)
  have hOff : U₀ = U ∩ axisᶜ := original_off_axis_source_eq ν C.chart
  have hClose : closure U₀ = closure U := by
    refine subset_antisymm (closure_mono ?_)
      (closure_minimal (original_off_axis_cover_dense ν C.chart) isClosed_closure)
    intro z hz
    rw [hOff] at hz
    exact hz.1
  have hs (u v : Z) : ContDiff ℝ ∞ (fun z => coverMetric z u v) := by
    simp_rw [hPair]
    exact original_full_axis_cone_pairing_smooth ν b a ha u v
  have hp (z u : Z) (hu : u ≠ 0) : 0 < coverMetric z u u := by
    rw [hPair]
    exact original_full_axis_cone_pairing_positive ν b a z u hu
  have hNative : ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s)) (u v : Z),
      D.metric.tensor (ASDAdjoint.coverPoint ν (D.normalCharts s) z)
        (ASDAdjoint.coverTangent ν (D.normalCharts s) z u)
        (ASDAdjoint.coverTangent ν (D.normalCharts s) z v) =
      originalFullAxisConePairing ν b a z.val u v := by
    intro z u v
    have hn : N0 z.val ≠ 0 :=
      ((Set.ext_iff.mp (original_off_axis_source_eq ν (D.normalCharts s)) z.val).mp z.property).2
    have hnc : ¬ (ASDGeometry.normalUniformizingCoordinates ν z.val 2 = 0 ∧
        ASDGeometry.normalUniformizingCoordinates ν z.val 3 = 0) :=
      fun h => hn ((original_uniformizing_normal_axis_iff ν z.val).mp h)
    calc
      _ = ASDGeometry.coneTensor ν b a (ASDGeometry.normalUniformizingCoordinates ν z.val)
          (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z.val u)
          (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z.val v) := by
        rw [original_cover_tangent_normal_chart G ν (D.normalCharts s) z hnc u,
          original_cover_tangent_normal_chart G ν (D.normalCharts s) z hnc v]
        exact hMetric.2.1.2.2 s _ z.property.1 hnc _ _
      _ = _ := original_cone_cover_equals_full_axis_pairing (Nat.ne_of_gt hMetric.1) b a _ u v hn
  have hActual (z : U₀) (u v : Z) :
      D.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
        (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v) =
        coverMetric z.val u v := by
    have hPin : C.chart = D.normalCharts s := hGeom.atlasReduction.1 s
    rw [← hPin] at hNative
    exact (hNative z u v).trans (hPair z.val u v).symm
  have hDet (z : Z) : 0 < Matrix.det (gram z) := by
    rw [hGram]
    exact coverGram_pos ν b a ha z
  have hRhoSmooth : ContDiff ℝ ∞ ρ :=
    (determinant_smooth (fun i j => hs (d i) (d j))).sqrt (fun z => (hDet z).ne')
  have hRhoPos (z : Z) : 0 < ρ z := Real.sqrt_pos.2 (hDet z)
  refine ⟨hOff,hClose,hs,hp,hActual,hRhoSmooth,hRhoPos,?_,
    compact_density_bounds ρ hRhoSmooth.continuous hRhoPos,weighted_normal_axis_zero ρ⟩
  intro k z
  change Real.sqrt (Matrix.det (gram (ASDAdjoint.deckCoordinates ν k z))) =
    Real.sqrt (Matrix.det (gram z))
  rw [hGram (ASDAdjoint.deckCoordinates ν k z),hGram z,
    coverGram_det,coverGram_det,base_deck]

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
