import KnotHolonomy.P002I02.MetricChristoffel

/-! Metric lowering of the constructed Christoffel formula. This verifies its
actual coordinate Koszul identity rather than postulating a connection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set Matrix
open scoped Topology ContDiff BigOperators MatrixOrder

namespace KnotHolonomy.P002I02
open ContractRevision20261117.SourceForward0306
open ContractRevision20261109.SourcePositiveMetricGram
universe u
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}

@[simp] theorem nativeCoordinateFunctional_basis (j k : Fin A.dimension) :
    nativeCoordinateFunctional (A := A) j (nativeCoordinateBasis (A := A) k) =
      if j = k then 1 else 0 := by
  change (nativeCoordinateBasis (A := A)).toBasis.coord j
    ((nativeCoordinateBasis (A := A)).toBasis k) = _
  rw [Module.Basis.coord_apply, Module.Basis.repr_self]
  simp only [Finsupp.single_apply]
  split_ifs <;> simp_all

variable (g : NativeMetricData A)

theorem metricChristoffel_basis (i : A.Chart) (x : A.Model)
    (j k : Fin A.dimension) :
    metricChristoffel g i x (nativeCoordinateBasis j) (nativeCoordinateBasis k) =
      ∑ out : Fin A.dimension, metricChristoffelSymbol g i x out j k •
        nativeCoordinateBasis out := by
  rw [metricChristoffel_apply]
  simp only [nativeCoordinateFunctional_basis]
  simp

def metricKoszulCoefficient (i : A.Chart) (x : A.Model)
    (j k l : Fin A.dimension) : ℝ :=
  (1 / 2 : ℝ) *
    (fderiv ℝ (fun y => nativeCoordinateGram g i y l k) x (nativeCoordinateBasis j) +
      fderiv ℝ (fun y => nativeCoordinateGram g i y j l) x (nativeCoordinateBasis k) -
      fderiv ℝ (fun y => nativeCoordinateGram g i y j k) x (nativeCoordinateBasis l))

theorem metricChristoffelSymbol_eq_inverse_mulVec (i : A.Chart) (x : A.Model)
    (out j k : Fin A.dimension) :
    metricChristoffelSymbol g i x out j k =
      ((nativeCoordinateGram g i x)⁻¹ *ᵥ metricKoszulCoefficient g i x j k) out := by
  unfold metricChristoffelSymbol Matrix.mulVec dotProduct metricKoszulCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The lowered coefficients are precisely the original coordinate Koszul
formula, with no independent metric-compatibility premise. -/
theorem metricChristoffel_Koszul_basis (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (j k l : Fin A.dimension) :
    g.tensor i x
      (metricChristoffel g i x (nativeCoordinateBasis j) (nativeCoordinateBasis k))
      (nativeCoordinateBasis l) = metricKoszulCoefficient g i x j k l := by
  let G := nativeCoordinateGram g i x
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (metricGram_det_pos (nativeCoordinateBasis (A := A)).toBasis
      (g.tensor i x) (g.symmetric i x hx) (g.positive i x hx)))
  have hInv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hdet
  calc
    g.tensor i x
        (metricChristoffel g i x (nativeCoordinateBasis j) (nativeCoordinateBasis k))
        (nativeCoordinateBasis l) =
        ∑ out : Fin A.dimension, G l out * metricChristoffelSymbol g i x out j k := by
      rw [metricChristoffel_basis]
      simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro out _
      rw [g.symmetric i x hx (nativeCoordinateBasis out) (nativeCoordinateBasis l)]
      change _ * G l out = G l out * _
      ring
    _ = (G *ᵥ G⁻¹ *ᵥ metricKoszulCoefficient g i x j k) l := by
      simp_rw [metricChristoffelSymbol_eq_inverse_mulVec]
      rfl
    _ = metricKoszulCoefficient g i x j k l := by
      rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

#print axioms metricChristoffel_Koszul_basis
end KnotHolonomy.P002I02
