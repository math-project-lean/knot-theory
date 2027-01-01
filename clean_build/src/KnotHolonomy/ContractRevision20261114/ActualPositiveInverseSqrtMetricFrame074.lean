import KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
import KnotHolonomy.ContractRevision20261114.ActualAlt4PositiveGramReadback074
import Mathlib.Analysis.Matrix.Order

/-!
SOURCE-FIRST / UNBUILT. Construct a pointwise frame from the SAME positive
bilinear metric, using the literal inverse-CFC-square-root formula. Its
positive change determinant and Gram identity are OUTPUTS, not new SOURCE
or caller assumptions. No replacement norm/metric or global instance.

Positivity here is RELATIVE TO THE ORDERED INPUT BASIS b. This does not
identify b with the original physical cap orientation: incoming signs,
A6 orientation comparison and original +1 remain untouched. In particular
no signed heat orientation or full-axis volume conclusion is inferred.
Only pointwise algebra is needed; joint smoothness of the chosen frame,
connection derivatives, physical all-slot/L2 and PD remain separate.
No algebraic/physical 1/n occurs. ChildLean/import/probe/guard0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ContractRevision20261114.ActualPositiveInverseSqrtMetricFrame074
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open ActualAlt4PositiveGramReadback074
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal columns of the inverse positive square root in b. This
is the same finite formula as original CovariantSobolev.metricFrame. -/
def inverseSqrtMetricFrame (b : Module.Basis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (i : ι) : E :=
  ∑ j : ι, ((CFC.sqrt (metricGram b B))⁻¹ j i) • b j

/-- The change matrix is determined by the actual constructed vectors. -/
theorem inverseSqrtMetricFrame_toMatrix (b : Module.Basis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    b.toMatrix (inverseSqrtMetricFrame b B) = (CFC.sqrt (metricGram b B))⁻¹ := by
  classical
  ext i j
  change b.repr (∑ k : ι, ((CFC.sqrt (metricGram b B))⁻¹ k j) • b k) i = _
  simp [Finsupp.single_apply]

/-- Positivity on ALL nonzero tangent vectors constructs a positive
b-relative orthonormalization. No desired frame/determinant premise. -/
theorem inverseSqrtMetricFrame_positive_Gram (b : Module.Basis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u) :
    0 < (b.toMatrix (inverseSqrtMetricFrame b B)).det ∧
      (b.toMatrix (inverseSqrtMetricFrame b B)).transpose * metricGram b B *
        (b.toMatrix (inverseSqrtMetricFrame b B)) = 1 := by
  classical
  let G : Matrix ι ι ℝ := metricGram b B
  let S : Matrix ι ι ℝ := CFC.sqrt G
  let M : Matrix ι ι ℝ := S⁻¹
  have hG : G.PosDef := metricGram_posDef b B hs hp
  have hGdet : 0 < G.det := hG.det_pos
  have hnonneg : 0 ≤ G := hG.posSemidef.nonneg
  have hSPSD : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have htrans : S.transpose = S := by
    have hh : S.conjTranspose = S := hSPSD.isHermitian.eq
    ext i j
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
      using congrArg (fun A : Matrix ι ι ℝ => A i j) hh
  have hsq : S * S = G := by
    simpa only [pow_two] using (CFC.sq_sqrt G)
  have hdetSq : S.det * S.det = G.det := by
    simpa only [Matrix.det_mul] using congrArg Matrix.det hsq
  have hdetNonneg : 0 ≤ S.det := hSPSD.det_nonneg
  have hdetPos : 0 < S.det := by nlinarith
  have hSM : S * M = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr (ne_of_gt hdetPos))
  have hdetSM : S.det * M.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hSM
  have hMpos : 0 < M.det := by
    by_contra hn
    have hle : M.det ≤ 0 := le_of_not_gt hn
    have hproduct : S.det * M.det ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdetPos) hle
    linarith only [hproduct, hdetSM]
  have horth : M.transpose * G * M = 1 := by
    calc
      M.transpose * G * M = M.transpose * (S * S) * M := by rw [hsq]
      _ = (S * M).transpose * (S * M) := by
        rw [Matrix.transpose_mul, htrans]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSM]; simp
  rw [inverseSqrtMetricFrame_toMatrix]
  exact ⟨hMpos, horth⟩

/-- EVERY genuine complex-valued real Alt4 has the actual metric-density
cancellation on this produced frame. No supplied positive-frame hypothesis,
factorial, conjugation, physical orientation identification or 1/n. -/
theorem inverseSqrtMetricFrame_Alt4_density_cancel
    (B : E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u : E4, u ≠ 0 → 0 < B u u)
    (τ : E4 [⋀^Fin 4]→L[ℝ] ℂ) :
    metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis B •
      τ (inverseSqrtMetricFrame (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis B) =
        τ (fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  obtain ⟨hA, horth⟩ := inverseSqrtMetricFrame_positive_Gram b B hs hp
  exact arbitraryAlt4_positiveGram_density_cancel τ (inverseSqrtMetricFrame b B)
    (metricGram b B) (metricGram_det_pos b B hs hp) hA horth

end KnotHolonomy.ContractRevision20261114.ActualPositiveInverseSqrtMetricFrame074
