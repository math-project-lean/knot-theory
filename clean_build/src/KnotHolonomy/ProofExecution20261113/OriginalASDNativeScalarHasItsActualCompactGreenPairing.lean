import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarGraphHasItsActualCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing

universe u


open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation

#eval IO.eprintln "B1040:BEGIN:NOT_PASS"

private abbrev Model4 := Model 4
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev basis4 := EuclideanSpace.basisFun (Fin 4) ℝ

private abbrev dir (f : Model4 → ℝ) (z : Model4) (i : Fin 4) :=
  fderiv ℝ f z (basis4 i)

private theorem dir_sum {ι : Type*} (s : Finset ι) {f : ι → Model4 → ℝ}
    {z : Model4} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (v : Fin 4) :
    dir (fun x => ∑ i ∈ s, f i x) z v = ∑ i ∈ s, dir (f i) z v := by
  classical
  have h := (HasFDerivAt.fun_sum (u := s) fun i hi => (hf i hi).hasFDerivAt).fderiv
  exact DFunLike.congr_fun h (basis4 v) |>.trans (by simp only [sum_apply])

private theorem dir_mul {f h : Model4 → ℝ} {z : Model4}
    (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) (i : Fin 4) :
    dir (fun x => f x * h x) z i = dir f z i * h z + f z * dir h z i := by
  change fderiv ℝ (f * h) z (basis4 i) = _
  rw [(hf.hasFDerivAt.mul hh.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem det_entry_smooth {U : Set Model4} (A : Model4 → Mat4)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
  simp_rw [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ hσ
  apply ContDiffOn.mul contDiffOn_const
  apply contDiffOn_prod
  intro i hi
  exact hA (σ i) i

private theorem inverse_entry_smooth {U : Set Model4} (A : Model4 → Mat4)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hN : ∀ x ∈ U, (A x).det ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) U := by
  have hd := det_entry_smooth A hA
  have ha : ContDiffOn ℝ ∞ (fun x => (A x).adjugate i j) U := by
    simp_rw [Matrix.adjugate_apply]
    apply det_entry_smooth (fun x => (A x).updateRow j (Pi.single i (1 : ℝ)))
    intro p q
    by_cases hp : p = j
    · subst p
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simpa only [Matrix.updateRow_apply, hp, ite_false] using hA p q
  have h : ContDiffOn ℝ ∞ (fun x => ((A x).det)⁻¹ * (A x).adjugate i j) U :=
    (hd.inv hN).mul ha
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using h

private theorem inverse_metric_direction {U : Set Model4} (hU : IsOpen U)
    {A : Model4 → Mat4} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hN : ∀ x ∈ U, (A x).det ≠ 0)
    {z : Model4} (hz : z ∈ U) (i : Fin 4) (Γ : Mat4)
    (hΓ : (fun j k => dir (fun y => A y j k) z i : Mat4) =
      Γ.transpose * A z + A z * Γ) :
    (fun j k => dir (fun y => (A y)⁻¹ j k) z i : Mat4) =
      -(A z)⁻¹ * Γ.transpose - Γ * (A z)⁻¹ := by
  classical
  let D : Mat4 := fun j k => dir (fun y => A y j k) z i
  let H : Mat4 := fun j k => dir (fun y => (A y)⁻¹ j k) z i
  have hD (j k : Fin 4) : DifferentiableAt ℝ (fun y => A y j k) z :=
    (((hA j k) z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hH (j k : Fin 4) : DifferentiableAt ℝ (fun y => (A y)⁻¹ j k) z :=
    (((inverse_entry_smooth A hA hN j k) z hz).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have left (y : Model4) (hy : y ∈ U) : (A y)⁻¹ * A y = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hN y hy))
  have right : A z * (A z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hN z hz))
  have hzero : H * A z + (A z)⁻¹ * D = 0 := by
    ext j k
    have he : (fun y => ∑ l : Fin 4, (A y)⁻¹ j l * A y l k) =ᶠ[𝓝 z]
        (fun _ => (1 : Mat4) j k) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      simpa only [Matrix.mul_apply] using congrArg (fun M : Mat4 => M j k) (left y hy)
    have hf : dir (fun y => ∑ l : Fin 4, (A y)⁻¹ j l * A y l k) z i = 0 := by
      change fderiv ℝ _ z (basis4 i) = 0
      rw [show fderiv ℝ (fun y => ∑ l : Fin 4, (A y)⁻¹ j l * A y l k) z =
        fderiv ℝ (fun _ : Model4 => (1 : Mat4) j k) z from he.fderiv_eq]
      simp
    have hp := dir_sum Finset.univ
      (f := fun l y => (A y)⁻¹ j l * A y l k)
      (fun l _ => (hH j l).mul (hD l k)) i
    have hs (l : Fin 4) := dir_mul (hH j l) (hD l k) i
    simpa only [hs, Finset.sum_add_distrib, H, D, Matrix.add_apply, Matrix.mul_apply,
      Matrix.zero_apply] using hp.symm.trans hf
  have hcalc := congrArg (fun B : Mat4 => B * (A z)⁻¹) hzero
  change (H * A z + (A z)⁻¹ * D) * (A z)⁻¹ = 0 * (A z)⁻¹ at hcalc
  rw [add_mul, mul_assoc H, right, mul_one, zero_mul] at hcalc
  have he : H = -((A z)⁻¹ * D * (A z)⁻¹) := eq_neg_of_add_eq_zero_left hcalc
  change H = _
  rw [he, show D = Γ.transpose * A z + A z * Γ from hΓ, mul_add, add_mul]
  have h1 : (A z)⁻¹ * (Γ.transpose * A z) * (A z)⁻¹ = (A z)⁻¹ * Γ.transpose := by
    rw [mul_assoc (A z)⁻¹, mul_assoc Γ.transpose, right, mul_one]
  have h2 : (A z)⁻¹ * (A z * Γ) * (A z)⁻¹ = Γ * (A z)⁻¹ := by
    rw [← mul_assoc (A z)⁻¹ (A z) Γ, left z hz, one_mul]
  rw [h1, h2, neg_add, neg_mul, sub_eq_add_neg]

#eval IO.eprintln "B1040:INVERSE_GRAM_DIFFERENTIATION:NOT_PASS"



private theorem divergence_of_dual {Ginv : Model4 → Mat4} {α : Fin 4 → Model4 → ℝ}
    {z : Model4} (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => Ginv y i j) z)
    (hα : ∀ j, DifferentiableAt ℝ (α j) z)
    (hInv : ∀ i j k, dir (fun y => Ginv y j k) z i =
      -(∑ l : Fin 4, Ginv z j l * Γ k i l) -
        ∑ l : Fin 4, Γ j i l * Ginv z l k) :
    let V := fun (i : Fin 4) y => ∑ j : Fin 4, Ginv y i j * α j y
    (∑ i : Fin 4, (dir (V i) z i + ∑ j : Fin 4, Γ i i j * V j z)) =
      ∑ i : Fin 4, ∑ j : Fin 4, Ginv z i j *
        (dir (α j) z i - ∑ k : Fin 4, Γ k i j * α k z) := by
  intro V
  have hV (i : Fin 4) : dir (V i) z i =
      ∑ j : Fin 4, (dir (fun y => Ginv y i j) z i * α j z +
        Ginv z i j * dir (α j) z i) := by
    change dir (fun y => ∑ j : Fin 4, Ginv y i j * α j y) z i = _
    have h := dir_sum Finset.univ (f := fun j y => Ginv y i j * α j y)
      (fun j _ => (hG i j).mul (hα j)) i
    have hmul (j : Fin 4) := dir_mul (hG i j) (hα j) i
    simpa only [hmul] using h
  calc
    _ = ∑ i : Fin 4, ((∑ j : Fin 4, (dir (fun y => Ginv y i j) z i * α j z +
        Ginv z i j * dir (α j) z i)) + ∑ j : Fin 4, Γ i i j * V j z) := by
      exact Finset.sum_congr rfl fun i _ => congrArg (fun t => t + _) (hV i)
    _ = _ := by
      simp only [hInv, V, Fin.sum_univ_succ]
      ring

#eval IO.eprintln "B1040:DUAL_DIVERGENCE_INDEX_CANCELLATION:NOT_PASS"

private theorem metric_gram_contraction
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (o : OrthonormalBasis (Fin 4) ℝ V) (e : Fin 4 → V)
    (G : Mat4) (hG : ∀ i j, G i j = inner ℝ (e i) (e j))
    (hL : G⁻¹ * G = 1)
    (hE : ∀ v : V, v = ∑ i : Fin 4, (∑ j : Fin 4, G⁻¹ i j * inner ℝ (v) (e j)) • e i)
    (B : MultilinearMap ℝ (fun _ : Fin 2 => V) W) :
    (∑ i : Fin 4, B ![o i, o i]) =
      ∑ j : Fin 4, ∑ k : Fin 4, G⁻¹ j k • B ![e j,e k] := by
  classical
  let A : Mat4 := fun j i => inner ℝ (e j) (o i)
  have hA : G = A * A.transpose := by
    ext i j
    rw [hG, Matrix.mul_apply]
    calc
      _ = inner ℝ (∑ k : Fin 4, inner ℝ (e i) (o k) • o k) (e j) := by
        congr 1
        simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm] using (o.sum_repr (e i)).symm
      _ = _ := by
        simp only [sum_inner, real_inner_smul_left, Matrix.transpose_apply, A]
        apply Finset.sum_congr rfl
        intro k _
        rw [real_inner_comm (o k) (e j)]
  have hSym : G.transpose = G := by
    ext i j
    simp only [Matrix.transpose_apply, hG, real_inner_comm (e j) (e i)]
  let R := G⁻¹ * A
  have hRR : R * R.transpose = G⁻¹ := by
    simp only [R, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSym]
    rw [← mul_assoc (G⁻¹ * A), mul_assoc G⁻¹, ← hA, hL, one_mul]
  have hO (i : Fin 4) : o i = ∑ j : Fin 4, R j i • e j := by
    conv_lhs => rw [hE (o i)]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [R, Matrix.mul_apply, A, real_inner_comm (o i)]
  calc
    _ = ∑ i : Fin 4, B ![∑ j : Fin 4, R j i • e j, ∑ j : Fin 4, R j i • e j] := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hO i]
    _ = _ := by
      rw [← hRR]
      exact bilinear_diagonal_frame_change B e R

#eval IO.eprintln "B1040:INVERSE_GRAM_BILINEAR_TRACE:NOT_PASS"



section Charts

open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model4 M]
  [IsManifold (𝓡 4) ∞ M]

private theorem inverse_chart_metric_smooth (g : SmoothMetric (n := 4) M) (a : M)
    (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => (chartMetric g a y)⁻¹ i j)
      (extChartAt (𝓡 4) a).target := by
  refine inverse_entry_smooth (chartMetric g a) (ChartMetricCoefficients.chartMetric_smooth g a) ?_ i j
  intro y hy
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (ChartLeviCivita.chartMetric_posDef g a y hy).isUnit).ne_zero

private theorem chartwise_divergence_formula (g : SmoothMetric (n := 4) M) (a : M)
    (α : Fin 4 → Model4 → ℝ)
    (hα : ∀ j, ContDiffOn ℝ ∞ (α j) (extChartAt (𝓡 4) a).target)
    (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
    let G := chartMetric g a
    let Γ := christoffel g a z
    let V := fun (i : Fin 4) y => ∑ j : Fin 4, (G y)⁻¹ i j * α j y
    (∑ i : Fin 4, (dir (V i) z i + ∑ j : Fin 4, Γ i i j * V j z)) =
      ∑ i : Fin 4, ∑ j : Fin 4, (G z)⁻¹ i j *
        (dir (α j) z i - ∑ k : Fin 4, Γ k i j * α k z) := by
  intro G Γ V
  have hU : IsOpen (extChartAt (𝓡 4) a).target := isOpen_extChartAt_target a
  have ha (j : Fin 4) := ((hα j z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hg (i j : Fin 4) :=
    (((inverse_chart_metric_smooth g a i j) z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  refine divergence_of_dual Γ hg ha ?_
  intro i j k
  let C : Mat4 := fun out l => Γ out i l
  have hC : (fun j k => dir (fun y => G y j k) z i : Mat4) =
      C.transpose * G z + G z * C := by
    ext j k
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simpa only [C, G, Γ, Matrix.transpose_apply, mul_comm (chartMetric g a z j _)] using
      ChartLeviCivita.christoffel_metric_compatible g a z hz i j k
  have hinv := inverse_metric_direction hU (A := G)
    (ChartMetricCoefficients.chartMetric_smooth g a)
    (fun y hy => ((Matrix.isUnit_iff_isUnit_det _).mp
      (ChartLeviCivita.chartMetric_posDef g a y hy).isUnit).ne_zero) hz i C hC
  have read := congrArg (fun A : Mat4 => A j k) hinv
  simpa only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
    C, Finset.sum_neg_distrib, neg_mul] using read

private theorem chart_lift_coordinate_value (a : M) (X : VectorField (n := 4) (M := M))
    {z : Model4} (hz : z ∈ (extChartAt (𝓡 4) a).target) (f : Fin 4 → ℝ)
    (hX : X ((extChartAt (𝓡 4) a).symm z) =
      ∑ j : Fin 4, f j • chartFrame a z j) (i : Fin 4) :
    chartVector a X z i = f i := by
  let c := extChartAt (𝓡 4) a
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hcomp
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm z)))
    (mfderiv (𝓡 4) 𝓘(ℝ, Model4) c (c.symm z) (X (c.symm z))) i = _
  rw [hX]
  have hb (k : Fin 4) : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm z)))
      (mfderiv (𝓡 4) 𝓘(ℝ, Model4) c (c.symm z) (chartFrame a z k)) = basis4 k := by
    unfold chartFrame
    have hv := DFunLike.congr_fun hcomp
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (basis4 k))
    simp only [ContinuousLinearMap.comp_apply] at hv
    exact (congrArg _ hv).trans ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).apply_symm_apply _)
  simp only [map_sum, map_smul, hb, basis4]
  change (∑ j : Fin 4, f j • EuclideanSpace.basisFun (Fin 4) ℝ j) i = f i
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr
    ((WithLp.toLp 2 f : Model4))
  have hrepr (j : Fin 4) : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr
      (WithLp.toLp 2 f : Model4) j = f j := by
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  simp_rw [hrepr] at h
  exact congrArg (fun x : Model4 => x i) h

end Charts

#eval IO.eprintln "B1040:ACTUAL_FIXED_CHART_INVERSE_GRAM:NOT_PASS"


section FixedNativeChart

set_option linter.style.haveILetI false

open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Fixed-chart chain rule for the actual coordinate vector. -/
private theorem scalarCoordinate_chain :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (f : ASDGeometry.Complement G → ℝ)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ) f ((extChartAt (𝓡 4) a).symm z) →
      ∀ (v : Model 4),
      mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) a).symm z)
        (nativeChartCoordinateField (𝓡 4) a v ((extChartAt (𝓡 4) a).symm z)) =
        fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro a f z hz hf v
  rw [nativeChartCoordinateField_inverseChart (𝓡 4) a v hz]
  have hinv : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) a).symm z := by
    exact ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hf hinv
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv] at h
  have hv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) = v :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).apply_symm_apply v
  simp only [ContinuousLinearMap.comp_apply] at h
  change fderiv ℝ (f ∘ (extChartAt (𝓡 4) a).symm) z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) = _ at h
  rw [hv] at h
  exact h.symm

/-- Reconstruction in the actual fixed chart by the inverse metric Gram
matrix. This makes the nondegeneracy step in the Koszul calculation explicit. -/
private theorem chartGram_reconstruct :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (V : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target →
      V ((extChartAt (𝓡 4) a).symm z) =
        ∑ i : Fin 4, (∑ j : Fin 4, (chartMetric g a z)⁻¹ i j *
          g.tensor ((extChartAt (𝓡 4) a).symm z)
            (V ((extChartAt (𝓡 4) a).symm z))
            (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j)
              ((extChartAt (𝓡 4) a).symm z))) • chartFrame a z i := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a V z hz
  let c : Fin 4 → ℝ := fun i => (chartVector a V z) i
  let k : Fin 4 → ℝ := fun j => g.tensor ((extChartAt (𝓡 4) a).symm z)
    (V ((extChartAt (𝓡 4) a).symm z))
    (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j)
      ((extChartAt (𝓡 4) a).symm z))
  have hk : k = (chartMetric g a z).mulVec c := by
    funext j
    have hf : nativeChartCoordinateField (𝓡 4) a
        (EuclideanSpace.basisFun (Fin 4) ℝ j)
        ((extChartAt (𝓡 4) a).symm z) = chartFrame a z j := by
      simpa only [chartFrame] using
        (nativeChartCoordinateField_inverseChart (𝓡 4) a
          (EuclideanSpace.basisFun (Fin 4) ℝ j) hz)
    dsimp only [k]
    rw [hf, g.symmetric _ (V ((extChartAt (𝓡 4) a).symm z)) (chartFrame a z j),
      ← FirstCovariantTensor.chartFrame_reconstruct a V z hz]
    simp only [map_sum, map_smul,
      smul_eq_mul, Matrix.mulVec, dotProduct, c, chartMetric]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hc : (chartMetric g a z)⁻¹.mulVec k = c := by
    rw [hk, Matrix.mulVec_mulVec, ChartLeviCivita.chartMetric_inverse_mul g a z hz, Matrix.one_mulVec]
  conv_lhs => rw [← FirstCovariantTensor.chartFrame_reconstruct a V z hz]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := congrFun hc i
  simpa only [Matrix.mulVec, dotProduct, c, k] using h.symm

/-- Coordinate fields in the actual fixed chart genuinely commute. -/
private theorem chartCoordinate_mlieBracket_zero :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (z : Model 4),
      z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j : Fin 4),
      _root_.VectorField.mlieBracket (𝓡 4)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j))
        ((extChartAt (𝓡 4) a).symm z) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro a z hz i j
  exact nativeChartCoordinateField_mlieBracket (𝓡 4) a _ _
    ((extChartAt (𝓡 4) a).map_target hz)

/-- Directional derivatives of metric pairings of coordinate fields are the
literal derivatives of the metric matrix in the same fixed chart. -/
private theorem chartMetric_directional :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j k : Fin 4),
      mvfderiv (𝓡 4) (fun x => g.tensor x
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j) x)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ k) x))
        ((extChartAt (𝓡 4) a).symm z)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
          ((extChartAt (𝓡 4) a).symm z)) =
      fderiv ℝ (fun y => chartMetric g a y j k) z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a z hz i j k
  let e := extChartAt (𝓡 4) a
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun l => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hX (l : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, X l x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) e.source := by
    intro x hx
    exact (LeviCivitaSmooth.coordinateField_smoothAt a _ hx).contMDiffWithinAt
  let f : ASDGeometry.Complement G → ℝ := fun x => g.tensor x (X j x) (X k x)
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (e.symm z) := by
    have hs := LeviCivitaSmooth.metric_pairing_contMDiffOn g e.source
      (isOpen_extChartAt_source (I := 𝓡 4) a) (X j) (X k) (hX j) (hX k)
    exact ((hs (e.symm z) (e.map_target hz)).contMDiffAt
      ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds (e.map_target hz))).mdifferentiableAt (by simp)
  have hc := scalarCoordinate_chain a f z hz hf (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have he : (f ∘ e.symm) =ᶠ[nhds z] (fun y => chartMetric g a y j k) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz] with y hy
    dsimp only [e]
    simp only [Function.comp_apply, f, X, chartMetric,
      nativeChartCoordinateField_inverseChart (𝓡 4) a _ hy, chartFrame]
  rw [he.fderiv_eq] at hc
  exact hc

/-- Koszul's formula in the actual fixed chart, before inverse-Gram
reconstruction. -/
private theorem chartCoordinate_leviCivita_pairing :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j k : Fin 4),
      g.tensor ((extChartAt (𝓡 4) a).symm z)
        (leviCivitaFormula g
          (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j))
          (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
          ((extChartAt (𝓡 4) a).symm z))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ k)
          ((extChartAt (𝓡 4) a).symm z)) =
      (fderiv ℝ (fun y => chartMetric g a y j k) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
       fderiv ℝ (fun y => chartMetric g a y k i) z (EuclideanSpace.basisFun (Fin 4) ℝ j) -
       fderiv ℝ (fun y => chartMetric g a y i j) z (EuclideanSpace.basisFun (Fin 4) ℝ k)) / 2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a z hz i j k
  let x := (extChartAt (𝓡 4) a).symm z
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun l => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hx : x ∈ (extChartAt (𝓡 4) a).source := (extChartAt (𝓡 4) a).map_target hz
  have hX (l : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun y => (⟨y, X l y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) x :=
    (LeviCivitaSmooth.coordinateField_smoothAt a _ hx).mdifferentiableAt (by simp)
  have hk := LeviCivitaKoszul.koszul g x (X i) (X j) (X k) (hX i) (hX j) (hX k)
  have hb (s t : Fin 4) : _root_.VectorField.mlieBracket (𝓡 4) (X s) (X t) x = 0 :=
    chartCoordinate_mlieBracket_zero a z hz s t
  have hd (s t v : Fin 4) : mvfderiv (𝓡 4) (fun y => g.tensor y (X s y) (X t y)) x (X v x) =
      fderiv ℝ (fun y => chartMetric g a y s t) z (EuclideanSpace.basisFun (Fin 4) ℝ v) :=
    chartMetric_directional g a z hz v s t
  simpa only [hb, hd, map_zero, zero_apply, sub_zero, add_zero, x, X] using hk

/-- The original pointwise Levi-Civita formula transported to one fixed
actual chart agrees with that chart's Christoffel formula. -/
private theorem chartCoordinate_leviCivita :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target → ∀ (i j : Fin 4),
      leviCivitaFormula g
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ j))
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i))
        ((extChartAt (𝓡 4) a).symm z) =
      ∑ k : Fin 4, christoffel g a z k i j • chartFrame a z k := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro g a z hz i j
  let X : Fin 4 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun l => nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ l)
  let V := leviCivitaFormula g (X j) (X i)
  change V ((extChartAt (𝓡 4) a).symm z) = _
  rw [chartGram_reconstruct g a V z hz]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  have hsym (l : Fin 4) : (fun y => chartMetric g a y l i) =
      (fun y => chartMetric g a y i l) := by
    funext y
    exact g.symmetric _ (chartFrame a y l) (chartFrame a y i)
  unfold christoffel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  change (chartMetric g a z)⁻¹ k l *
    g.tensor ((extChartAt (𝓡 4) a).symm z) (V ((extChartAt (𝓡 4) a).symm z))
      (X l ((extChartAt (𝓡 4) a).symm z)) = _
  rw [chartCoordinate_leviCivita_pairing g a z hz i j l, hsym l]
  have hsym' : (fun y => chartMetric g a y j l) = (fun y => chartMetric g a y l j) := by
    funext y
    exact g.symmetric _ (chartFrame a y j) (chartFrame a y l)
  rw [hsym']
  ring


end FixedNativeChart

#eval IO.eprintln "B1040:FIXED_NATIVE_CHART_KOSZUL:NOT_PASS"


section GermLocality

open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model4 M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
private theorem chart_precompose_germ {V : Type*} {a : M} {z : Model4}
    (hz : z ∈ (extChartAt (𝓡 4) a).target) {f g : M → V}
    (h : f =ᶠ[𝓝 ((extChartAt (𝓡 4) a).symm z)] g) :
    f ∘ (extChartAt (𝓡 4) a).symm =ᶠ[𝓝 z] g ∘ (extChartAt (𝓡 4) a).symm :=
  ((continuousOn_extChartAt_symm (I := 𝓡 4) a z hz).continuousAt
    ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz)).eventually h

private theorem coord_precompose_smooth {a : M} {f : M → ℝ}
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) {z : Model4}
    (hz : z ∈ (extChartAt (𝓡 4) a).target) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt (𝓡 4) a).symm) z := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (hf _).comp z ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz))

omit [IsManifold (𝓡 4) ∞ M] in
private theorem leviCivita_germ {g : SmoothMetric (n := 4) M} {q : M}
    {X X' Y Y' : CovariantSobolev.VectorField (n := 4) (M := M)}
    (hX : ∀ᶠ p in 𝓝 q, X p = X' p) (hY : ∀ᶠ p in 𝓝 q, Y p = Y' p) :
    leviCivitaFormula g Y X q = leviCivitaFormula g Y' X' q := by
  let c := extChartAt (𝓡 4) q
  let z := c q
  have hq : q ∈ c.source := mem_extChartAt_source q
  have hz : z ∈ c.target := c.map_source hq
  have hinv : c.symm z = q := c.left_inv hq
  have hc : ContinuousAt c.symm z :=
    ((continuousOn_extChartAt_symm (I := 𝓡 4) q z hz).continuousAt
      ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hz))
  have eY : chartVector q Y =ᶠ[𝓝 z] chartVector q Y' := by
    have hY' : ∀ᶠ p in 𝓝 (c.symm z), Y p = Y' p := hinv.symm ▸ hY
    filter_upwards [hc.eventually hY'] with p hp
    exact congrArg _ hp
  have eX : chartVector q X z = chartVector q X' z := by
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm z)))
      (mfderiv (𝓡 4) 𝓘(ℝ, Model4) c (c.symm z) (X (c.symm z))) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (c.symm z)))
          (mfderiv (𝓡 4) 𝓘(ℝ, Model4) c (c.symm z) (X' (c.symm z)))
    have hXq : q ∈ {p : M | X p = X' p} := mem_of_mem_nhds hX
    have heq : X (c.symm z) = X' (c.symm z) := by
      rw [hinv]
      exact hXq
    rw [heq]
  have hy : chartVector q Y z = chartVector q Y' z := eY.eq_of_nhds
  have hd := eY.fderiv_eq (𝕜 := ℝ)
  change (∑ out : Fin 4, ((fderiv ℝ (chartVector q Y) z (chartVector q X z)) out +
    ∑ i : Fin 4, ∑ j : Fin 4, christoffel g q z out i j * (chartVector q X z) i *
      (chartVector q Y z) j) • chartFrame q z out) = _
  change _ = (∑ out : Fin 4, ((fderiv ℝ (chartVector q Y') z (chartVector q X' z)) out +
    ∑ i : Fin 4, ∑ j : Fin 4, christoffel g q z out i j * (chartVector q X' z) i *
      (chartVector q Y' z) j) • chartFrame q z out)
  rw [eX, hy, hd]

end GermLocality

#eval IO.eprintln "B1040:SAME_CHART_GERM_LOCALITY:NOT_PASS"



section OriginalFrameReadouts

open CovariantSobolev
open PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.GaugeGeometry

private def ordered_inner {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (dA dB : V →ₗ[ℝ] W) : MultilinearMap ℝ (fun _ : Fin 2 => V) ℝ where
  toFun v := inner ℝ (dA (v 1)) (dB (v 0))
  map_update_add' v i x y := by
    fin_cases i <;>
      simp [Function.update, inner_add_left, inner_add_right, Fin.isValue]
  map_update_smul' v i c x := by
    fin_cases i <;>
      simp [Function.update, real_inner_smul_left, real_inner_smul_right, Fin.isValue]

private theorem first_readout_inner {r : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Q : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) (dT dW : Fin 4 → V) :
    let read := fun (d : Fin 4 → V) =>
      (WithLp.toLp 2 (fun e : (Fin 1 → Fin 4) × Fin r => Q (d (e.1 0)) e.2) :
        JetValue (n := 4) (r := r) 0 1)
    inner ℝ (read dT) (read dW) = ∑ i : Fin 4, inner ℝ (dT i) (dW i) := by
  intro read
  simp only [PiLp.inner_apply, read]
  rw [Fintype.sum_prod_type]
  let f : (Fin 1 → Fin 4) ≃ Fin 4 :=
    { toFun := fun v => v 0
      invFun := fun i _ => i
      left_inv := fun v => funext fun j => congrArg v (Subsingleton.elim 0 j)
      right_inv := fun _ => rfl }
  apply Fintype.sum_equiv f
  intro v
  exact (PiLp.inner_apply (Q (dT (v 0))) (Q (dW (v 0)))).symm.trans
    (Q.inner_map_map _ _)

private theorem chart_metric_trace_readout
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    {W : Type*} [AddCommGroup W] [Module ℝ W] :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (z : Model4), z ∈ (extChartAt (𝓡 4) a).target →
      let q := (extChartAt (𝓡 4) a).symm z
      ∀ (B : MultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) W),
        (∑ i : Fin 4, B ![metricFrame g q i,metricFrame g q i]) =
          ∑ i : Fin 4, ∑ j : Fin 4, (chartMetric g a z)⁻¹ i j •
            B ![nativeChartCoordinateField (𝓡 4) a (basis4 i) q,
              nativeChartCoordinateField (𝓡 4) a (basis4 j) q] := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro g a z hz q B
  let eq := toNative g q
  let e : Fin 4 → PhysicalTangentMetric.PhysicalTangent g q :=
    fun i => eq.symm (chartFrame a z i)
  let o := CFCMetricReadout.originalMetricONB g q
  let C := B.compLinearMap (fun _ => eq.toLinearMap)
  have he (i : Fin 4) : nativeChartCoordinateField (𝓡 4) a (basis4 i) q =
      chartFrame a z i := by
    simpa only [q, chartFrame] using
      (nativeChartCoordinateField_inverseChart (𝓡 4) a (basis4 i) hz)
  have hv (v : PhysicalTangentMetric.PhysicalTangent g q) :
      v = ∑ i : Fin 4, (∑ j : Fin 4,
        (chartMetric g a z)⁻¹ i j * inner ℝ v (e j)) • e i := by
    have hInner (j : Fin 4) : inner ℝ v (e j) = g.tensor q (eq v) (chartFrame a z j) := by
      change g.tensor q (eq v) (eq (e j)) = _
      rw [show eq (e j) = chartFrame a z j from eq.apply_symm_apply _]
    let Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
      FiberBundle.extend Model4 (eq v)
    have hY : Y q = eq v := FiberBundle.extend_apply_self _ _
    have h := chartGram_reconstruct g a Y z hz
    change Y q = ∑ i : Fin 4, (∑ j : Fin 4,
      (chartMetric g a z)⁻¹ i j * g.tensor q (Y q)
        (nativeChartCoordinateField (𝓡 4) a (basis4 j) q)) • chartFrame a z i at h
    apply eq.injective
    calc
      eq v = ∑ i : Fin 4, (∑ j : Fin 4,
          (chartMetric g a z)⁻¹ i j * g.tensor q (eq v) (chartFrame a z j)) • chartFrame a z i := by
        simpa only [hY, he] using h
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, show eq (e i) = chartFrame a z i from eq.apply_symm_apply _]
        congr 1
  have hk (i j : Fin 4) : chartMetric g a z i j = inner ℝ (e i) (e j) := by
    change g.tensor q (chartFrame a z i) (chartFrame a z j) = g.tensor q (eq (e i)) (eq (e j))
    rw [show eq (e i) = chartFrame a z i from eq.apply_symm_apply _,
      show eq (e j) = chartFrame a z j from eq.apply_symm_apply _]
  have hcontract := metric_gram_contraction o e (chartMetric g a z) hk
    (ChartLeviCivita.chartMetric_inverse_mul g a z hz) hv C
  have hO (i : Fin 4) : eq (o i) = metricFrame g q i := by
    change toNative g q (CFCMetricReadout.originalMetricONB g q i) = _
    have h := congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i
    rw [h, LinearEquiv.apply_symm_apply]
  have h₁ (i : Fin 4) : C ![o i,o i] = B ![metricFrame g q i,metricFrame g q i] := by
    change B (fun j => eq (![o i,o i] j)) = _
    congr 1
    funext j
    fin_cases j <;> exact hO i
  have h₂ (i j : Fin 4) : C ![e i,e j] =
      B ![nativeChartCoordinateField (𝓡 4) a (basis4 i) q,
        nativeChartCoordinateField (𝓡 4) a (basis4 j) q] := by
    change B (fun k => eq (![e i,e j] k)) = _
    congr 1
    funext k
    fin_cases k
    · exact (eq.apply_symm_apply _).trans (he i).symm
    · exact (eq.apply_symm_apply _).trans (he j).symm
  simpa only [h₁,h₂] using hcontract

end OriginalFrameReadouts

#eval IO.eprintln "B1040:SAME_ACTUAL_CFC_PAIRING:NOT_PASS"



set_option linter.style.haveILetI false in
private theorem actual_weight_one_first_jet_coordinate
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (U : ASDAdjoint.CovariantTensor E 0) (q : ASDGeometry.Complement G)
      (index : (Fin 1 → Fin 4) × Fin r),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D b (fun _ => 1) U 1 q index =
        CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel q b
          (D (fun p => U p 0) q (CovariantSobolev.metricFrame g q (index.1 0))) index.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D r b U q index
  let ad := ASDAdjoint.AdjointModel
  let v := CovariantSobolev.metricFrame g q (index.1 0)
  let slots : Fin (tensorRank 0 1) → TangentSpace (𝓡 4) q :=
    fun j => metricFrame g q (index.1 (show Fin 1 from j))
  change 1 * metricFiberCoefficient ad b q (jetAt ad g D U 1 q slots) index.2 =
      CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
        (D (fun p => U p 0) q v) index.2
  have he : slots = fun _ => v := by
    funext j
    exact congrArg (fun i => metricFrame g q (index.1 i)) (Subsingleton.elim (show Fin 1 from j) 0)
  have hv : jetAt ad g D U 1 q slots = D (fun p => U p 0) q v :=
    (congrArg (jetAt ad g D U 1 q) he).trans
      (original_adjoint_scalar_first_native_jet_value E J g D U q v)
  rw [one_mul, hv]
  rfl

#eval IO.eprintln "B1040:SAME_WEIGHT_ONE_ADJOINT_JET_COORDINATE:NOT_PASS"



private theorem actual_metric_volume_locally_finite
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ → IsLocallyFiniteMeasure μ := by
  let := G.ambientCharts
  let := G.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ
  refine ⟨fun q => ?_⟩
  let c := extChartAt (𝓡 4) q
  have hTarget := isOpen_extChartAt_target (I := 𝓡 4) q
  have hSource := isOpen_extChartAt_source (I := 𝓡 4) q
  have hq : q ∈ c.source := mem_extChartAt_source q
  have hz : c q ∈ c.target := c.map_source hq
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hTarget (c q) hz
  let C := Metric.closedBall (c q) (ε / 2)
  have hC : C ⊆ c.target :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hBall
  have hCcompact : IsCompact C := isCompact_closedBall _ _
  have hCn : C ∈ 𝓝 (c q) := Metric.closedBall_mem_nhds _ (half_pos hε)
  let U := c.source ∩ c ⁻¹' C
  have hU : U ∈ 𝓝 q := inter_mem (hSource.mem_nhds hq)
    (((continuousOn_extChartAt (I := 𝓡 4) q q hq).continuousAt
      (hSource.mem_nhds hq)).preimage_mem_nhds hCn)
  let ρ := AdjointCoordinateDensity.density G g q
  have hρ := (AdjointCoordinateDensity.density_contDiffOn (G := G) g q).continuousOn
  obtain ⟨B,hB⟩ := hCcompact.bddAbove_image (hρ.mono hC)
  have hBound (z : Model4) (hx : z ∈ C) : ρ z ≤ B := hB ⟨z,hx,rfl⟩
  let η := (volume : Measure Model4).restrict c.target
  let w : Model4 → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z)
  have hMap : Measure.map c (μ.restrict c.source) = η.withDensity w := by
    have h := MetricVolumeChartRestriction.metricVolume_map_restrict_open (G := G)
      g q μ hμ c.target hTarget Subset.rfl
    change Measure.map c (μ.restrict (c.source ∩ c ⁻¹' c.target)) = η.withDensity w at h
    have heq : c.source ∩ c ⁻¹' c.target = c.source :=
      inter_eq_left.mpr fun _ hp => c.map_source hp
    rwa [heq] at h
  have hmc := MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) q μ
  have hRead : μ U = (η.withDensity w) C := by
    rw [← hMap, Measure.map_apply_of_aemeasurable hmc Metric.isClosed_closedBall.measurableSet,
      Measure.restrict_apply' hSource.measurableSet, inter_comm]
  refine ⟨U,hU,?_⟩
  rw [hRead, withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
  have hLE : (∫⁻ z in C, w z ∂η) ≤ ∫⁻ _ in C, ENNReal.ofReal B ∂η := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet (μ := η)] with z h
    exact ENNReal.ofReal_le_ofReal (hBound z h)
  exact hLE.trans_lt (by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((Measure.restrict_le_self (μ := (volume : Measure Model4)) (s := c.target) C).trans_lt
        hCcompact.measure_lt_top))

#eval IO.eprintln "B1040:SAME_VOLUME_LOCALLY_FINITE:NOT_PASS"


private theorem chart_compact_green :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (T W : ASDAdjoint.CovariantTensor E 0),
    CovariantSobolev.SmoothTensor ad T → CovariantSobolev.SmoothTensor ad W →
    IsCompact (closure {q : P | W q 0 ≠ 0}) →
    let Δ := OriginalASDDataToCoulombQuotient.scalarNativeDeltaCore E J g A.val.val DA;
    let grad := fun (u : ASDAdjoint.CovariantTensor E 0) (q : P) =>
      OriginalASDDataToCoulombQuotient.originalScalarGradientCoefficientIsometry r
        (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) u (1 : ℕ) q);
    let pairing := fun q : P => inner ℝ (Δ T q 0) (W q 0);
    let energy := fun q : P => inner ℝ (grad T q) (grad W q);
    ∀ a : P, closure {q : P | W q 0 ≠ 0} ⊆ (extChartAt (𝓡 4) a).source →
    Integrable pairing μ ∧ Integrable energy μ ∧
      (∫ q : P, pairing q ∂μ) = ∫ q : P, energy q ∂μ
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E J
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ ad b r hGeom A DA T W hT hW hSupport Δ grad pairing energy a hChartSupport
  let σ : ASDAdjoint.Section E := fun q => T q 0
  let τ : ASDAdjoint.Section E := fun q => W q 0
  have hσ : ASDAdjoint.SmoothSection E J σ :=
    original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  have hτ : ASDAdjoint.SmoothSection E J τ :=
    original_smooth_scalar_tensor_has_smooth_native_section E J W hW
  let firstT := DA.val σ
  let firstW := DA.val τ
  let secondT := AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val DA T hT 2
  let coord (a : P) (i : Fin 4) : CovariantSobolev.VectorField (n := 4) (M := P) :=
    nativeChartCoordinateField (𝓡 4) a (basis4 i)
  let α (a : P) (j : Fin 4) (z : Model4) :=
    let q := (extChartAt (𝓡 4) a).symm z
    inner ℝ (firstT q (coord a j q)) (τ q)
  let β (a : P) (i j : Fin 4) (z : Model4) :=
    let q := (extChartAt (𝓡 4) a).symm z
    inner ℝ (firstT q (coord a j q)) (firstW q (coord a i q))
  have hGerm (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) (j : Fin 4) :
      ∃ Y : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P)) ∧
        ∀ᶠ q in 𝓝 ((extChartAt (𝓡 4) a).symm z), Y q = coord a j q := by
    let c := extChartAt (𝓡 4) a
    exact original_local_smooth_section_has_global_germ
      (F := Model4) (V := TangentSpace (𝓡 4) (M := P)) c.source (isOpen_extChartAt_source a)
      (c.symm z) (c.map_target hz) (coord a j)
      (fun _ hq => (LeviCivitaSmooth.coordinateField_smoothAt a (basis4 j) hq).contMDiffWithinAt)
  have hFirstT (Y : CovariantSobolev.VectorField (n := 4) (M := P))
      (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P))) :
      ASDAdjoint.SmoothSection E J (fun q => firstT q (Y q)) :=
    original_native_scalar_covariant_directional_section_smooth E J g A.val.val DA T hT Y hY
  have hFirstW (Y : CovariantSobolev.VectorField (n := 4) (M := P))
      (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P))) :
      ASDAdjoint.SmoothSection E J (fun q => firstW q (Y q)) :=
    original_native_scalar_covariant_directional_section_smooth E J g A.val.val DA W hW Y hY
  have hAlpha (a : P) (j : Fin 4) : ContDiffOn ℝ ∞ (α a j) (extChartAt (𝓡 4) a).target := by
    intro z hz
    obtain ⟨Y,hY,hYg⟩ := hGerm a z hz j
    let f : P → ℝ := fun q => inner ℝ (firstT q (Y q)) (τ q)
    have hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f :=
      (same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing S A DA
          (fun q => firstT q (Y q)) τ (hFirstT Y hY) hτ).1
    have he : f ∘ (extChartAt (𝓡 4) a).symm =ᶠ[𝓝 z] α a j := by
      apply chart_precompose_germ hz
        (g := fun q => inner ℝ (firstT q (coord a j q)) (τ q))
      filter_upwards [hYg] with q hq
      simp only [f, hq]
    exact ((coord_precompose_smooth hf hz).congr_of_eventuallyEq he.symm).contDiffWithinAt
  have hBeta (a : P) (i j : Fin 4) :
      ContDiffOn ℝ ∞ (β a i j) (extChartAt (𝓡 4) a).target := by
    intro z hz
    obtain ⟨X,hX,hXg⟩ := hGerm a z hz i
    obtain ⟨Y,hY,hYg⟩ := hGerm a z hz j
    let f : P → ℝ := fun q => inner ℝ (firstT q (Y q)) (firstW q (X q))
    have hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f :=
      (same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing S A DA
          (fun q => firstT q (Y q)) (fun q => firstW q (X q))
          (hFirstT Y hY) (hFirstW X hX)).1
    have he : f ∘ (extChartAt (𝓡 4) a).symm =ᶠ[𝓝 z] β a i j := by
      apply chart_precompose_germ hz
        (g := fun q => inner ℝ (firstT q (coord a j q)) (firstW q (coord a i q)))
      filter_upwards [hXg,hYg] with q hqX hqY
      simp only [f,hqX,hqY]
    exact ((coord_precompose_smooth hf hz).congr_of_eventuallyEq he.symm).contDiffWithinAt
  have hDerivative (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) (i j : Fin 4) :
      let q := (extChartAt (𝓡 4) a).symm z
      dir (α a j) z i - ∑ k : Fin 4, CovariantSobolev.christoffel g a z k i j * α a k z =
        inner ℝ (secondT q ![coord a i q, coord a j q]) (τ q) + β a i j z := by
    intro q
    obtain ⟨X,hX,hXg⟩ := hGerm a z hz i
    obtain ⟨Y,hY,hYg⟩ := hGerm a z hz j
    have hXq : q ∈ {p : P | X p = coord a i p} := mem_of_mem_nhds hXg
    have hYq : q ∈ {p : P | Y p = coord a j p} := mem_of_mem_nhds hYg
    change X q = coord a i q at hXq
    change Y q = coord a j q at hYq
    let ξ : ASDAdjoint.Section E := fun y => firstT y (Y y)
    let f : P → ℝ := fun y => inner ℝ (ξ y) (τ y)
    obtain ⟨hf,hfDeriv⟩ :=
      same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing S A DA
          ξ τ (hFirstT Y hY) hτ
    have he : f ∘ (extChartAt (𝓡 4) a).symm =ᶠ[𝓝 z] α a j := by
      apply chart_precompose_germ hz
        (g := fun q => inner ℝ (firstT q (coord a j q)) (τ q))
      filter_upwards [hYg] with p hp
      simp only [f, ξ, hp]
    have hdir :
        dir (α a j) z i =
          inner ℝ (DA.val ξ q (X q)) (τ q) + β a i j z := by
      have hd := scalarCoordinate_chain a f z hz ((hf q).mdifferentiableAt (by simp)) (basis4 i)
      rw [he.fderiv_eq] at hd
      change mvfderiv (𝓡 4) f q (coord a i q) = dir (α a j) z i at hd
      rw [← hXq, hfDeriv] at hd
      simpa only [hXq, ξ, hYq, β, firstW] using hd.symm
    have hCJ :
        CovariantSobolev.leviCivitaFormula g Y X q =
          ∑ k : Fin 4, CovariantSobolev.christoffel g a z k i j • coord a k q := by
      rw [leviCivita_germ hXg hYg, chartCoordinate_leviCivita g a z hz i j]
      apply Finset.sum_congr rfl
      intro k _
      have h := nativeChartCoordinateField_inverseChart (𝓡 4) a (basis4 k) hz
      change coord a k q = chartFrame a z k at h
      rw [h]
    have hSecond :
        secondT q ![coord a i q, coord a j q] =
          DA.val ξ q (X q) - firstT q (CovariantSobolev.leviCivitaFormula g Y X q) := by
      rw [← hXq, ← hYq]
      rw [congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A.val.val DA T hT 2 q) _]
      exact original_adjoint_scalar_second_jet_native_value E J g A.val.val DA T hT X Y hX hY q
    rw [hdir, hSecond, hCJ]
    rw [inner_sub_left]
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left]
    change _ + β a i j z - (∑ k : Fin 4, christoffel g a z k i j * α a k z) =
      _ - (∑ k : Fin 4, christoffel g a z k i j * α a k z) + β a i j z
    ring


  have hNativeEnergy (q : P) : energy q =
      ∑ i : Fin 4, inner ℝ (firstT q (CovariantSobolev.metricFrame g q i))
        (firstW q (CovariantSobolev.metricFrame g q i)) := by
    change inner ℝ (grad T q) (grad W q) = _
    change inner ℝ (originalScalarGradientCoefficientIsometry r _)
      (originalScalarGradientCoefficientIsometry r _) = _
    rw [(originalScalarGradientCoefficientIsometry r).inner_map_map]
    let e := CovariantSobolev.metricFrame g q
    let I := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
    have hi := first_readout_inner I (fun i => firstT q (e i)) (fun i => firstW q (e i))
    have hR (U : ASDAdjoint.CovariantTensor E 0) :
        weightedJet ad g DA.val b (fun _ => 1) U 1 q =
          (WithLp.toLp 2 (fun ix : (Fin 1 → Fin 4) × Fin r =>
            I (DA.val (fun p => U p 0) q (e (ix.1 0))) ix.2) :
            JetValue (n := 4) (r := r) 0 1) := by
      ext ix
      exact actual_weight_one_first_jet_coordinate E J g DA.val b U q ix
    rw [hR T, hR W]
    exact hi
  have hNativePairing (q : P) : pairing q =
      -(∑ i : Fin 4, inner ℝ (secondT q
        ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) (τ q)) := by
    let h := actual_metric_frame_trace g q (secondT q).toMultilinearMap
    have hj (v : Fin 2 → TangentSpace (𝓡 4) q) :
        secondT q v = CovariantSobolev.jetAt ad g DA.val T 2 q v :=
      congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A.val.val DA T hT 2 q) v
    have hm : Δ T q 0 =
        -(∑ i : Fin 4, secondT q
          ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) := by
      change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
        CovariantSobolev.jetAt ad g DA.val T 2 q
          ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = _
      congr 1
      have ht : (∑ i : Fin 4, secondT q ![metricFrame g q i,metricFrame g q i]) =
          ∑ i : Fin 4, ∑ j : Fin 4, (metricGram g q)⁻¹ i j •
            secondT q ![tangentFrame q i,tangentFrame q j] := h
      simpa only [hj] using ht.symm
    change inner ℝ (Δ T q 0) (τ q) = _
    rw [hm, inner_neg_left, sum_inner]
  have hEnergyChart (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
      energy ((extChartAt (𝓡 4) a).symm z) =
        ∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.chartMetric g a z)⁻¹ i j * β a i j z := by
    let q := (extChartAt (𝓡 4) a).symm z
    let B := ordered_inner (firstT q).toLinearMap (firstW q).toLinearMap
    rw [hNativeEnergy]
    exact chart_metric_trace_readout g a z hz B
  have hPairingChart (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
      pairing ((extChartAt (𝓡 4) a).symm z) =
        -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.chartMetric g a z)⁻¹ i j *
          inner ℝ (secondT ((extChartAt (𝓡 4) a).symm z)
            ![coord a i ((extChartAt (𝓡 4) a).symm z),coord a j ((extChartAt (𝓡 4) a).symm z)])
            (τ ((extChartAt (𝓡 4) a).symm z))) := by
    let q := (extChartAt (𝓡 4) a).symm z
    let B := (innerSL ℝ (τ q)).toLinearMap.compMultilinearMap (secondT q).toMultilinearMap
    rw [hNativePairing]
    congr 1
    have hB (v : Fin 2 → TangentSpace (𝓡 4) q) : B v = inner ℝ (secondT q v) (τ q) := by
      change inner ℝ (τ q) (secondT q v) = _
      exact real_inner_comm _ _
    have hd := chart_metric_trace_readout g a z hz B
    change (∑ i : Fin 4, B ![metricFrame g q i,metricFrame g q i]) =
      ∑ i : Fin 4, ∑ j : Fin 4, (chartMetric g a z)⁻¹ i j • B ![coord a i q,coord a j q] at hd
    calc
      _ = ∑ i : Fin 4, B ![metricFrame g q i,metricFrame g q i] :=
        Finset.sum_congr rfl fun i _ => (hB _).symm
      _ = _ := hd.trans (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => (chartMetric g a z)⁻¹ i j * t) (hB _))
  let V (a : P) (i : Fin 4) (z : Model4) :=
    ∑ j : Fin 4, (CovariantSobolev.chartMetric g a z)⁻¹ i j * α a j z
  have hV (a : P) (i : Fin 4) : ContDiffOn ℝ ∞ (V a i) (extChartAt (𝓡 4) a).target :=
    ContDiffOn.sum fun j _ => (inverse_chart_metric_smooth g a i j).mul (hAlpha a j)
  let D (a : P) (z : Model4) :=
    ∑ i : Fin 4, (dir (V a i) z i +
      ∑ j : Fin 4, CovariantSobolev.christoffel g a z i i j * V a j z)
  have hDiv (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
      D a z = energy ((extChartAt (𝓡 4) a).symm z) -
        pairing ((extChartAt (𝓡 4) a).symm z) := by
    have hc := chartwise_divergence_formula g a (α a) (hAlpha a) z hz
    change D a z = _ at hc
    rw [hc, hEnergyChart a z hz, hPairingChart a z hz]
    simp_rw [hDerivative a z hz, mul_add, Finset.sum_add_distrib]
    ring
  have hEnergyC (a : P) :
      ContDiffOn ℝ ∞ (energy ∘ (extChartAt (𝓡 4) a).symm) (extChartAt (𝓡 4) a).target := by
    have hSum : ContDiffOn ℝ ∞ (fun z : Model4 => ∑ i : Fin 4, ∑ j : Fin 4,
        (chartMetric g a z)⁻¹ i j * β a i j z) (extChartAt (𝓡 4) a).target := by
      apply ContDiffOn.sum
      intro i _
      apply ContDiffOn.sum
      intro j _
      exact (inverse_chart_metric_smooth g a i j).mul (hBeta a i j)
    exact hSum.congr fun z hz => hEnergyChart a z hz
  have hDivC (a : P) : ContDiffOn ℝ ∞ (D a) (extChartAt (𝓡 4) a).target := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.add
    · exact ((hV a i).fderiv_of_isOpen (isOpen_extChartAt_target a) (by simp)).clm_apply contDiffOn_const
    · exact ContDiffOn.sum fun j _ => (ChartLeviCivita.christoffel_smooth g a i i j).mul (hV a j)
  have hPairingC (a : P) :
      ContDiffOn ℝ ∞ (pairing ∘ (extChartAt (𝓡 4) a).symm) (extChartAt (𝓡 4) a).target :=
    ((hEnergyC a).sub (hDivC a)).congr fun z hz => by
      change pairing ((extChartAt (𝓡 4) a).symm z) =
        energy ((extChartAt (𝓡 4) a).symm z) - D a z
      rw [hDiv a z hz]
      ring



  have hτZero (q : P) (hq : q ∉ closure {p : P | W p 0 ≠ 0}) : τ q = 0 := by
    by_contra hn
    exact hq (subset_closure hn)
  have hEnergyZero (q : P) (hq : q ∉ closure {p : P | W p 0 ≠ 0}) : energy q = 0 := by
    have hn : ∀ᶠ p in 𝓝 q, τ p = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with p hp
      exact hτZero p hp
    have hd := DA.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hτ q).mdifferentiableAt (by simp)) (mdifferentiableAt_zeroSection _ _)
      (Filter.univ_mem : (Set.univ : Set P) ∈ 𝓝 q) hn
    have hDzero : firstW q = 0 := hd.trans DA.val.isCovariantDerivativeOnUniv.zero
    rw [hNativeEnergy]
    simp only [hDzero, zero_apply, inner_zero_right, Finset.sum_const_zero]
  have hPairingZero (q : P) (hq : q ∉ closure {p : P | W p 0 ≠ 0}) : pairing q = 0 := by
    change inner ℝ (Δ T q 0) (τ q) = 0
    rw [hτZero q hq,inner_zero_right]
  have hContinuous (f : P → ℝ)
      (hf : ∀ a : P, ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡 4) a).symm)
        (extChartAt (𝓡 4) a).target) : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro q
    let c := extChartAt (𝓡 4) q
    have hq : q ∈ c.source := mem_extChartAt_source q
    have hcn := (isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds hq
    have hcz := (isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds (c.map_source hq)
    have hs : ContinuousAt c q := (continuousOn_extChartAt (I := 𝓡 4) q q hq).continuousAt hcn
    have h := (((hf q (c q) (c.map_source hq)).continuousWithinAt).continuousAt hcz).comp hs
    apply h.congr_of_eventuallyEq
    filter_upwards [hcn] with y hy
    exact congrArg f (c.left_inv hy).symm
  let : IsLocallyFiniteMeasure μ := actual_metric_volume_locally_finite g μ hGeom.volume
  have hPI : Integrable pairing μ := (hContinuous pairing hPairingC).integrable_of_hasCompactSupport
    (hSupport.of_isClosed_subset isClosed_closure (closure_minimal (fun q hq => by
      by_contra hn; exact hq (hPairingZero q hn)) isClosed_closure))
  have hEI : Integrable energy μ := (hContinuous energy hEnergyC).integrable_of_hasCompactSupport
    (hSupport.of_isClosed_subset isClosed_closure (closure_minimal (fun q hq => by
      by_contra hn; exact hq (hEnergyZero q hn)) isClosed_closure))
  let c := extChartAt (𝓡 4) a
  let X : CovariantSobolev.VectorField (n := 4) (M := P) :=
    fun q => if q ∈ c.source then ∑ i : Fin 4, V a i (c q) • coord a i q else 0
  have hXZ (q : P) (hq : q ∉ closure {p : P | W p 0 ≠ 0}) : X q = 0 := by
    by_cases hqc : q ∈ c.source
    · have hA (j : Fin 4) : α a j (c q) = 0 := by
        change inner ℝ (firstT (c.symm (c q)) (coord a j (c.symm (c q)))) (τ (c.symm (c q))) = 0
        rw [c.left_inv hqc, hτZero q hq, inner_zero_right]
      have hV0 (i : Fin 4) : V a i (c q) = 0 := by simp [V,hA]
      simp [X,hqc,hV0]
    · simp [X,hqc]
  have hXs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) P)) := by
    intro q
    by_cases hq : q ∈ c.source
    · have hcn := (isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hq
      have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model4) ∞ c q :=
        contMDiffAt_extChartAt' (I := 𝓡 4) (n := ∞) (by simpa [c,extChartAt_source] using hq)
      have hv (i : Fin 4) : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => V a i (c q)) q :=
        (contMDiffAt_iff_contDiffAt.mpr (((hV a i) (c q) (c.map_source hq)).contDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds (c.map_source hq)))).comp q hc
      have H : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,∑ i : Fin 4, V a i (c p) • coord a i p⟩ :
            TangentBundle (𝓡 4) P)) q :=
        ContMDiffAt.sum_section fun i _ =>
          (hv i).smul_section (LeviCivitaSmooth.coordinateField_smoothAt a (basis4 i) hq)
      apply H.congr_of_eventuallyEq
      filter_upwards [hcn] with p hp
      have hx : X p = ∑ i : Fin 4, V a i (c p) • coord a i p := by
        unfold X
        exact ite_eq_left hp
      rw [hx]
    · have hn : q ∉ closure {p : P | W p 0 ≠ 0} := fun h => hq (hChartSupport h)
      have Hz : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,0⟩ : TangentBundle (𝓡 4) P)) q := contMDiffAt_zeroSection ℝ (TangentSpace (𝓡 4) (M := P))
      apply Hz.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with p hp
      rw [hXZ p hp]
  have hSupportX : closure {q : P | X q ≠ 0} ⊆ closure {p : P | W p 0 ≠ 0} := by
    apply closure_minimal _ isClosed_closure
    intro q hq
    by_contra h
    exact hq (hXZ q h)
  have hXread (z : Model4) (hz : z ∈ c.target) (i : Fin 4) : CovariantSobolev.chartVector a X z i = V a i z := by
    apply chart_lift_coordinate_value a X hz (fun i => V a i z)
    change X (c.symm z) = ∑ j : Fin 4, V a j z • chartFrame a z j
    unfold X
    split
    · rw [c.right_inv hz]
      apply Finset.sum_congr rfl
      intro j _
      have hh := nativeChartCoordinateField_inverseChart (𝓡 4) a (basis4 j) hz
      change coord a j (c.symm z) = chartFrame a z j at hh
      rw [hh]
    · exact False.elim (‹c.symm z ∉ c.source› (c.map_target hz))
  let dx := fun z => ∑ i : Fin 4,
    (dir (fun y => CovariantSobolev.chartVector a X y i) z i +
      ∑ j : Fin 4, CovariantSobolev.christoffel g a z i i j * CovariantSobolev.chartVector a X z j)
  have hdx (z : Model4) (hz : z ∈ c.target) : dx z = D a z := by
    have hE (i : Fin 4) : (fun y => CovariantSobolev.chartVector a X y i) =ᶠ[𝓝 z] V a i := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz] with y hy
      exact hXread y hy i
    simp only [dx,D,dir,hXread z hz,fun i => (hE i).fderiv_eq (𝕜 := ℝ)]
  obtain ⟨_,_,hZero⟩ :=
    (same_original_chart_native_divergence_integrates_to_zero_in_its_metric_volume S hGeom a).2
      X hXs ⟨hSupport.of_isClosed_subset isClosed_closure hSupportX,hSupportX.trans hChartSupport⟩
  change (∫ q : P, dx (c q) ∂(μ.restrict c.source)) = 0 at hZero
  have hEq : (fun q : P => energy q - pairing q) =ᵐ[μ.restrict c.source] fun q => dx (c q) := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet
      (μ := μ)] with q hq
    rw [hdx (c q) (c.map_source hq), hDiv a (c q) (c.map_source hq),c.left_inv hq]
  have hZero' : (∫ q : P, energy q - pairing q ∂μ) = 0 := by
    calc
      _ = ∫ q : P, energy q - pairing q ∂(μ.restrict c.source) := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
          rw [hEnergyZero q (fun h => hq (hChartSupport h)),
              hPairingZero q (fun h => hq (hChartSupport h)),sub_zero]
      _ = _ := (integral_congr_ae hEq).trans hZero
  refine ⟨hPI,hEI,?_⟩
  rw [integral_sub hEI hPI] at hZero'
  exact (sub_eq_zero.mp hZero').symm


#eval IO.eprintln "B1040:CHART_COMPACT_GREEN:NOT_PASS"

theorem same_original_native_scalar_laplacian_and_gradient_have_their_compact_green_pairing :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (T W : ASDAdjoint.CovariantTensor E 0),
    CovariantSobolev.SmoothTensor ad T → CovariantSobolev.SmoothTensor ad W →
    IsCompact (closure {q : P | W q 0 ≠ 0}) →
    let Δ := OriginalASDDataToCoulombQuotient.scalarNativeDeltaCore E J g A.val.val DA;
    let grad := fun (u : ASDAdjoint.CovariantTensor E 0) (q : P) =>
      OriginalASDDataToCoulombQuotient.originalScalarGradientCoefficientIsometry r
        (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) u (1 : ℕ) q);
    let pairing := fun q : P => inner ℝ (Δ T q 0) (W q 0);
    let energy := fun q : P => inner ℝ (grad T q) (grad W q);
    Integrable pairing μ ∧ Integrable energy μ ∧
      (∫ q : P, pairing q ∂μ) = ∫ q : P, energy q ∂μ
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E J
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ ad b r hGeom A DA T W hT hW hSupport Δ grad pairing energy
  let := G.ambientSecondCountable
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Model4 P
  let : SigmaCompactSpace P := inferInstance
  obtain ⟨Φ,hSub⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed
    (𝓡 4) (s := closure {q : P | W q 0 ≠ 0}) isClosed_closure
  let C := closure {q : P | W q 0 ≠ 0}
  have hI : {i | (tsupport (Φ i) ∩ C).Nonempty}.Finite :=
    Φ.locallyFinite.closure.finite_nonempty_inter_compact hSupport
  let I := hI.toFinset
  let Wi : C → ASDAdjoint.CovariantTensor E 0 := fun i q => Φ i q • W q
  have hWi (i : C) : CovariantSobolev.SmoothTensor ad (Wi i) :=
    original_smooth_scalar_mul_tensor E J (Φ i) (Φ i).contMDiff 0 W hW
  have hWiValue (i : C) (q : P) : Wi i q 0 = Φ i q • W q 0 := rfl
  have hKWi (i : C) : closure {q : P | Wi i q 0 ≠ 0} ⊆ tsupport (Φ i) ∩ C := by
    apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
    intro q hq
    apply And.intro <;> apply subset_closure
    · by_contra h
      exact hq (by rw [hWiValue, Function.notMem_support.mp h, zero_smul])
    · by_contra h
      have hz : W q 0 = 0 := Classical.not_not.mp h
      exact hq (by rw [hWiValue, hz, smul_zero])
  have hResult (i : C) :=
    chart_compact_green S hGeom A DA T (Wi i) hT (hWi i)
      (hSupport.of_isClosed_subset isClosed_closure ((hKWi i).trans inter_subset_right))
      i.val ((hKWi i).trans (inter_subset_left.trans
        (by simpa only [extChartAt_source] using hSub i)))
  have hPartition (q : P) (hq : q ∈ C) : ∑ i ∈ I, Φ i q = 1 := by
    have hF : Function.support (fun i : C => Φ i q) ⊆ I := by
      intro i hi
      exact hI.mem_toFinset.mpr ⟨q,subset_closure hi,hq⟩
    rw [← finsum_eq_sum_of_support_subset _ hF]
    exact Φ.sum_eq_one hq
  have hSum (q : P) : (∑ i ∈ I, Wi i q 0) = W q 0 := by
    change (∑ i ∈ I, Φ i q • W q 0) = _
    by_cases hq : q ∈ C
    · rw [← Finset.sum_smul, hPartition q hq, one_smul]
    · have hWq : W q 0 = 0 := by
        by_contra hn
        exact hq (subset_closure hn)
      simp only [hWq, smul_zero, Finset.sum_const_zero]
  have hP (q : P) : (∑ i ∈ I, inner ℝ (Δ T q 0) (Wi i q 0)) = pairing q := by
    rw [← inner_sum,hSum]
  have hSect (i : C) : ASDAdjoint.SmoothSection E J (fun q => Wi i q 0) :=
    original_smooth_scalar_tensor_has_smooth_native_section E J (Wi i) (hWi i)
  have hCovSum (s : Finset C) (q : P) :
      DA.val (fun p => ∑ i ∈ s, Wi i p 0) q =
        ∑ i ∈ s, DA.val (fun p => Wi i p 0) q := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact DA.val.isCovariantDerivativeOnUniv.zero
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hS : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun p => (⟨p, ∑ i ∈ s, Wi i p 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) q :=
        ContMDiffAt.sum_section fun i _ => hSect i q
      have hA := DA.val.isCovariantDerivativeOnUniv.add
        ((hSect a q).mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp))
      exact hA.trans (congrArg (fun v => DA.val (fun p => Wi a p 0) q + v) ih)
  have hGradSum (q : P) : (∑ i ∈ I, grad (Wi i) q) = grad W q := by
    let m := originalScalarGradientCoefficientIsometry r
    change (∑ i ∈ I, m (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) (Wi i) 1 q)) =
      m (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) W 1 q)
    rw [← map_sum]
    apply congrArg m
    ext ix
    let k0 : Fin (CovariantSobolev.tensorRank 0 1) := (0 : Fin 1)
    let v := CovariantSobolev.metricFrame g q (ix.1 k0)
    let Q := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
    have hJet : (∑ i ∈ I, DA.val (fun p => Wi i p 0) q v) = DA.val (fun p => W p 0) q v := by
      rw [← show (∑ i ∈ I, DA.val (fun p => Wi i p 0) q) v =
          ∑ i ∈ I, DA.val (fun p => Wi i p 0) q v from sum_apply ..,
        ← hCovSum]
      rw [show (fun p => ∑ i ∈ I, Wi i p 0) = (fun p => W p 0) from funext hSum]
    have hQ := congrArg (EuclideanSpace.proj ix.2)
      (show (∑ i ∈ I, Q (DA.val (fun p => Wi i p 0) q v)) =
        Q (DA.val (fun p => W p 0) q v) by rw [← map_sum, hJet])
    rw [map_sum] at hQ
    have hApply : (∑ i ∈ I, weightedJet ad g DA.val b (fun _ => 1) (Wi i) 1 q) ix =
        ∑ i ∈ I, weightedJet ad g DA.val b (fun _ => 1) (Wi i) 1 q ix :=
      map_sum (EuclideanSpace.proj ix) _ _
    rw [hApply]
    have hRead (U : ASDAdjoint.CovariantTensor E 0) :
        weightedJet ad g DA.val b (fun _ => 1) U 1 q ix =
          Q (DA.val (fun p => U p 0) q v) ix.2 :=
      actual_weight_one_first_jet_coordinate E J g DA.val b U q ix
    simp only [hRead]
    exact hQ
  have hE (q : P) : (∑ i ∈ I, inner ℝ (grad T q) (grad (Wi i) q)) = energy q := by
    rw [← inner_sum,hGradSum]
  have hPInt (i : C) : Integrable (fun q => inner ℝ (Δ T q 0) (Wi i q 0)) μ := (hResult i).1
  have hEInt (i : C) : Integrable (fun q => inner ℝ (grad T q) (grad (Wi i) q)) μ := (hResult i).2.1
  have hPfun : pairing = fun q => ∑ i ∈ I, inner ℝ (Δ T q 0) (Wi i q 0) :=
    funext fun q => (hP q).symm
  have hEfun : energy = fun q => ∑ i ∈ I, inner ℝ (grad T q) (grad (Wi i) q) :=
    funext fun q => (hE q).symm
  rw [hPfun,hEfun]
  refine ⟨integrable_finsetSum I (fun i _ => hPInt i),integrable_finsetSum I (fun i _ => hEInt i),?_⟩
  rw [integral_finsetSum I (fun i _ => hPInt i),integral_finsetSum I (fun i _ => hEInt i)]
  exact Finset.sum_congr rfl fun i _ => (hResult i).2.2


#eval IO.eprintln "B1040:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
