import KnotHolonomy.ProofExecution20261113.OriginalDeckPullbackKeepsItsActualNativeWeakCurvature
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
import KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow matrixRead)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (actualOrthogonalAffine rotatedNativeForm rotatedNativeOrderedJet)

def ExpectedActualAffineOrbitCurvatureUsesItsSameOrderedPhysicalRows : Prop :=
  ∀ (z : E4) (r : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (x : E4),
    let back := fun y : E4 => r⁻¹ • (y - z)
    let Af := fun i => r⁻¹ • rotatedNativeForm 0 R τ A i (back x)
    let Jf := fun i j => (r⁻¹)^2 • rotatedNativeOrderedJet 0 R τ J i j (back x)
    let F := fun i j y => curvatureRow (fun k => A k y) (fun l k => J l k y) i j
    ∀ i j, curvatureRow Af Jf i j =
      (r⁻¹)^2 • rotatedNativeOrderedJet 0 R τ F i j (back x)

def ExpectedActualPhysicalOrbitCurvatureKeepsItsSameStrongTwoMatrixRows : Prop :=
  ∀ (z : E4) (r : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2) (W : Set E4)
    (F : ℕ → Fin 4 → Fin 4 → E4 → V) (G : Fin 4 → Fin 4 → E4 → V),
    let back := fun y : E4 => r⁻¹ • (y - z)
    let P := (actualOrthogonalAffine 0 R ∘ back) '' W
    let μ := (volume : Measure E4).restrict P
    let μW := (volume : Measure E4).restrict W
    let Fn := fun n i j x => matrixRead ((r⁻¹)^2 •
      rotatedNativeOrderedJet 0 R τ (F n) i j (back x))
    let Gn := fun i j x => matrixRead ((r⁻¹)^2 •
      rotatedNativeOrderedJet 0 R τ G i j (back x))
    0 < r → MeasurableSet W →
    (∀ n i j, MemLp (F n i j) 2 μ) → (∀ i j, MemLp (G i j) 2 μ) →
    (∀ i j, Tendsto (fun n => eLpNorm (fun x => F n i j x - G i j x) 2 μ) atTop (𝓝 0)) →
    (∀ n i j, MemLp (Fn n i j) 2 μW) ∧ (∀ i j, MemLp (Gn i j) 2 μW) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (fun x => Fn n i j x - Gn i j x) 2 μW) atTop (𝓝 0)


open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (actualAd bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (the_actual_orthogonal_affine_keeps_its_own_restricted_volume)
open private curvature_of_rotated_rows from
  KnotHolonomy.ProofExecution20261113.OriginalDeckPullbackKeepsItsActualNativeWeakCurvature
open private scaled_matrix_read from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

theorem the_actual_affine_orbit_curvature_uses_its_same_ordered_physical_rows :
    ExpectedActualAffineOrbitCurvatureUsesItsSameOrderedPhysicalRows := by
  intro z r R τ A J x back Af Jf F i j
  let Ar := fun i => rotatedNativeForm 0 R τ A i (back x)
  let Jr := fun i j => rotatedNativeOrderedJet 0 R τ J i j (back x)
  let y := actualOrthogonalAffine 0 R (back x)
  have hRotate : curvatureRow Ar Jr i j = rotatedNativeOrderedJet 0 R τ F i j (back x) :=
    curvature_of_rotated_rows τ (fun a b => rotationEntry R a b)
      (fun k => A k y) (fun k l => J k l y) i j
  calc
    curvatureRow Af Jf i j = (r⁻¹)^2 • curvatureRow Ar Jr i j := by
      change curvatureRow (fun k => r⁻¹ • Ar k) (fun k l => (r⁻¹)^2 • Jr k l) i j = _
      unfold curvatureRow
      have hBracket : bracket (r⁻¹ • Ar i) (r⁻¹ • Ar j) =
          (r⁻¹)^2 • bracket (Ar i) (Ar j) := by
        change bracket.flip (r⁻¹ • Ar j) (r⁻¹ • Ar i) = _
        simp only [map_smul, _root_.smul_apply, ContinuousLinearMap.flip_apply,
          smul_smul, pow_two]
      rw [hBracket, smul_add, smul_sub]
    _ = _ := by rw [hRotate]

private theorem physical_pullback_restricted_volume
    (z : E4) (r : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (W : Set E4) (hr : 0 < r)
    (hW : MeasurableSet W) :
    let back := fun x : E4 => r⁻¹ • (x - z)
    let T := actualOrthogonalAffine 0 R ∘ back
    MeasurableEmbedding T ∧
      Measure.map T ((volume : Measure E4).restrict W) =
        ENNReal.ofReal (((r⁻¹)^4)⁻¹) • (volume : Measure E4).restrict (T '' W) := by
  intro back T
  let D := actualOrthogonalAffine 0 R
  have hBack : back = fun x : E4 => -(r⁻¹) • z + r⁻¹ • x := by
    funext x
    change r⁻¹ • (x - z) = _
    rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm (r⁻¹ • x)]
  obtain ⟨hBackEmb, hBackMeas, hBackMap, _⟩ :=
    the_actual_affine_overlap_measure_has_its_fourth_power_factor
      (-(r⁻¹) • z) r⁻¹ W (inv_pos.mpr hr) hW
  rw [← hBack] at hBackEmb hBackMeas hBackMap
  have hDEmb : MeasurableEmbedding D :=
    (the_actual_orthogonal_affine_keeps_its_own_restricted_volume
      0 R ∅ MeasurableSet.empty).1
  have hP : T '' W = D '' (back '' W) := (Set.image_image D back W).symm
  have hPMeas : MeasurableSet (T '' W) := hP ▸ hDEmb.measurableSet_image' hBackMeas
  have hDRestr := (the_actual_orthogonal_affine_keeps_its_own_restricted_volume
    0 R (T '' W) hPMeas).2.2.1
  have hPreimage : D ⁻¹' (T '' W) = back '' W := by
    rw [hP, Set.preimage_image_eq _ hDEmb.injective]
  have hDMap : Measure.map D (volume.restrict (back '' W)) = volume.restrict (T '' W) := by
    have hMap := hDRestr.map_eq
    change Measure.map D (volume.restrict (D ⁻¹' (T '' W))) = volume.restrict (T '' W) at hMap
    rw [hPreimage] at hMap
    exact hMap
  refine ⟨hDEmb.comp hBackEmb, ?_⟩
  change Measure.map (D ∘ back) (volume.restrict W) = _
  rw [← Measure.map_map hDEmb.measurable hBackEmb.measurable, hBackMap, Measure.map_smul, hDMap]
  exact hDEmb.measurable.aemeasurable

private def matrixReadLinear : V →L[ℝ] Matrix2 :=
  (show V →ₗ[ℝ] Matrix2 from
    { toFun := matrixRead
      map_add' := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
      map_smul' := scaled_matrix_read }).toContinuousLinearMap

private theorem strong_two_mapped_pullback
    {μ ν : Measure E4} {T : E4 → E4} {m : ℝ≥0∞}
    (hEmb : MeasurableEmbedding T) (hm : m ≠ ⊤) (hMap : Measure.map T ν = m • μ)
    (C : V →L[ℝ] Matrix2) {u : ℕ → E4 → V} {v : E4 → V}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun q => u n q - v q) 2 μ) atTop (𝓝 0)) :
    (∀ n, MemLp (fun x => C (u n (T x))) 2 ν) ∧
      MemLp (fun x => C (v (T x))) 2 ν ∧
      Tendsto (fun n => eLpNorm (fun x => C (u n (T x)) - C (v (T x))) 2 ν) atTop (𝓝 0) := by
  have hp : MeasurePreserving T ν (m • μ) := ⟨hEmb.measurable, hMap⟩
  have hpull {f : E4 → V} (hf : MemLp f 2 μ) : MemLp (fun x => C (f (T x))) 2 ν :=
    ((C.comp_memLp' hf).smul_measure hm).comp_measurePreserving hp
  refine ⟨fun n => hpull (hu n), hpull hv, ?_⟩
  have hNorm (n : ℕ) :
      eLpNorm (fun x => C (u n (T x)) - C (v (T x))) 2 ν =
        m ^ (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm (fun q => C (u n q) - C (v q)) 2 μ := by
    calc
      _ = eLpNorm (fun q => C (u n q) - C (v q)) 2 (Measure.map T ν) :=
        hEmb.eLpNorm_map_measure.symm
      _ = _ := by
        rw [hMap, eLpNorm_smul_measure_of_ne_zero_of_ne_top
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), smul_eq_mul]
  have hCLim : Tendsto (fun n => eLpNorm (fun q => C (u n q) - C (v q)) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top : _ ∨ ENNReal.ofReal ‖C‖ ≠ ⊤))
      (fun _ => zero_le) ?_
    intro n
    change eLpNorm (fun q => C (u n q) - C (v q)) 2 μ ≤
      ENNReal.ofReal ‖C‖ * eLpNorm (fun q => u n q - v q) 2 μ
    rw [show (fun q => C (u n q) - C (v q)) = C ∘ (fun q => u n q - v q) by
      funext q
      exact (C.map_sub _ _).symm]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (C.comp_memLp' ((hu n).sub hv)).aestronglyMeasurable
      (Eventually.of_forall fun q => C.le_opNorm (u n q - v q)) 2
  have hmPow : m ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hm
  simp only [hNorm]
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hCLim (Or.inr hmPow)

private theorem strong_two_finsetSum {ι : Type} {ν : Measure E4} (s : Finset ι)
    {u : ℕ → ι → E4 → Matrix2} {v : ι → E4 → Matrix2}
    (h : ∀ a ∈ s, (∀ n, MemLp (u n a) 2 ν) ∧ MemLp (v a) 2 ν ∧
      Tendsto (fun n => eLpNorm (fun x => u n a x - v a x) 2 ν) atTop (𝓝 0)) :
    (∀ n, MemLp (fun x => ∑ a ∈ s, u n a x) 2 ν) ∧
      MemLp (fun x => ∑ a ∈ s, v a x) 2 ν ∧
      Tendsto (fun n => eLpNorm (fun x => (∑ a ∈ s, u n a x) - ∑ a ∈ s, v a x) 2 ν)
        atTop (𝓝 0) := by
  refine ⟨fun n => memLp_finsetSum s (fun a ha => (h a ha).1 n),
    memLp_finsetSum s (fun a ha => (h a ha).2.1), ?_⟩
  have hlim : Tendsto (fun n => ∑ a ∈ s, eLpNorm (fun x => u n a x - v a x) 2 ν)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (s := s) (fun a ha => (h a ha).2.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) ?_
  intro n
  simp_rw [← Finset.sum_sub_distrib]
  have hsum : (∑ a ∈ s, fun x => u n a x - v a x) =
      (fun x => ∑ a ∈ s, (u n a x - v a x)) := by
    funext x
    exact Finset.sum_apply x s _
  rw [← hsum]
  exact eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

theorem the_actual_physical_orbit_curvature_keeps_its_same_strong_two_matrix_rows :
    ExpectedActualPhysicalOrbitCurvatureKeepsItsSameStrongTwoMatrixRows := by
  intro z r R τ W F G back P μ μW Fn Gn hr hW hF hG hlim
  let T := actualOrthogonalAffine 0 R ∘ back
  obtain ⟨hEmb, hMap⟩ := physical_pullback_restricted_volume z r R W hr hW
  change MeasurableEmbedding T at hEmb
  change Measure.map T μW = ENNReal.ofReal (((r⁻¹)^4)⁻¹) • μ at hMap
  have hRows (i j : Fin 4) :
      (∀ n, MemLp (Fn n i j) 2 μW) ∧ MemLp (Gn i j) 2 μW ∧
        Tendsto (fun n => eLpNorm (fun x => Fn n i j x - Gn i j x) 2 μW) atTop (𝓝 0) := by
    let C := matrixReadLinear.comp (actualAd τ).toContinuousLinearMap
    let c := fun a b => (r⁻¹)^2 * (rotationEntry R a i * rotationEntry R b j)
    let U := fun n a b x => c a b • C (F n a b (T x))
    let Z := fun a b x => c a b • C (G a b (T x))
    have hInner (a : Fin 4) := strong_two_finsetSum (ν := μW) (Finset.univ : Finset (Fin 4))
      (u := fun n b => U n a b) (v := fun b => Z a b)
      (fun b _ => strong_two_mapped_pullback hEmb ENNReal.ofReal_ne_top hMap (c a b • C)
        (fun n => hF n a b) (hG a b) (hlim a b))
    have hSum := strong_two_finsetSum (ν := μW) (Finset.univ : Finset (Fin 4))
      (u := fun n a x => ∑ b, U n a b x) (v := fun a x => ∑ b, Z a b x)
      (fun a _ => hInner a)
    have hRead (Q : Fin 4 → Fin 4 → E4 → V) (x : E4) :
        matrixRead ((r⁻¹)^2 • rotatedNativeOrderedJet 0 R τ Q i j (back x)) =
          ∑ a, ∑ b, c a b • C (Q a b (T x)) := by
      change matrixReadLinear ((r⁻¹)^2 • rotatedNativeOrderedJet 0 R τ Q i j (back x)) = _
      simp only [rotatedNativeOrderedJet, map_smul, map_sum, Finset.smul_sum, smul_smul]
      rfl
    simpa only [Fn, Gn, hRead, U, Z] using hSum
  exact ⟨fun n i j => (hRows i j).1 n, fun i j => (hRows i j).2.1, fun i j => (hRows i j).2.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows
