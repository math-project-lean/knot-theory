import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

/-! The literal Christoffel formula of the supplied original native metric.
Its full-chart smoothness is derived from metric smoothness and positivity.
The final boundary construction must instantiate g by the original metric;
no Christoffel field or higher-jet integrability assertion is assumed here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeChristoffel
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open NativeFiniteJets

universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)

def gram (g : NativeMetricData A) (i : A.Chart) (x : A.Model) :
    Matrix (Fin A.dimension) (Fin A.dimension) ℝ :=
  metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis (g.tensor i x)

def coefficient (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (out j k : Fin A.dimension) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin A.dimension, (gram A g i x)⁻¹ out l *
    (fderiv ℝ (fun y => gram A g i y l k) x
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ j) +
     fderiv ℝ (fun y => gram A g i y j l) x
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ k) -
     fderiv ℝ (fun y => gram A g i y j k) x
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ l))

theorem gramEntry_smooth (g : NativeMetricData A) (i : A.Chart)
    (j k : Fin A.dimension) :
    ContDiffOn ℝ ∞ (fun x => gram A g i x j k) (A.domain i) :=
  Geometry.GG37.nativeGramEntry_smooth A g i j k

theorem gramDerivative_smooth (g : NativeMetricData A) (i : A.Chart)
    (j k l : Fin A.dimension) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun y => gram A g i y j k) x
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ l)) (A.domain i) := by
  have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun y => gram A g i y j k) x)
      (A.domain i) :=
    (gramEntry_smooth A g i j k).fderiv_of_isOpen (A.domain_open i) (by simp)
  exact hd.clm_apply contDiffOn_const

theorem coefficient_smooth (g : NativeMetricData A) (i : A.Chart)
    (out j k : Fin A.dimension) :
    ContDiffOn ℝ ∞ (fun x => coefficient A g i x out j k) (A.domain i) := by
  apply ContDiffOn.mul contDiffOn_const
  apply ContDiffOn.sum
  intro l hl
  exact (Geometry.GG37.nativeInverseGramEntry_smooth A g i out l).mul
    (((gramDerivative_smooth A g i l k j).add
      (gramDerivative_smooth A g i j l k)).sub
      (gramDerivative_smooth A g i j k l))

def coordinate (j : Fin A.dimension) : A.Model →L[ℝ] ℝ :=
  ((EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis.coord j).toContinuousLinearMap

def monomial (out j k : Fin A.dimension) :
    A.Model →L[ℝ] A.Model →L[ℝ] A.Model :=
  (coordinate A j).smulRight ((coordinate A k).smulRight
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ out))

def christoffel (g : NativeMetricData A) (i : A.Chart) (x : A.Model) :
    A.Model →L[ℝ] A.Model →L[ℝ] A.Model :=
  ∑ out : Fin A.dimension, ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
    coefficient A g i x out j k • monomial A out j k

theorem christoffel_smooth (g : NativeMetricData A) (i : A.Chart) :
    ContDiffOn ℝ ∞ (christoffel A g i) (A.domain i) := by
  apply ContDiffOn.sum
  intro out ho
  apply ContDiffOn.sum
  intro j hj
  apply ContDiffOn.sum
  intro k hk
  let Q : ℝ →L[ℝ] A.Model →L[ℝ] A.Model →L[ℝ] A.Model :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (monomial A out j k)
  have hQ := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ)
    (F := A.Model →L[ℝ] A.Model →L[ℝ] A.Model) (n := ∞) Q
  exact hQ.comp_contDiffOn (coefficient_smooth A g i out j k)

theorem christoffel_apply (g : NativeMetricData A) (i : A.Chart)
    (x v w : A.Model) :
    christoffel A g i x v w =
      ∑ out : Fin A.dimension, ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
        (coefficient A g i x out j k * coordinate A j v * coordinate A k w) •
          EuclideanSpace.basisFun (Fin A.dimension) ℝ out := by
  simp only [christoffel, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    monomial, ContinuousLinearMap.smulRight_apply, smul_smul, mul_assoc]

/-- Pointwise equality is a readback of the ORIGINAL Christoffel formula,
with a genuine local metric equality. Derivatives use equality on a neighborhood. -/
theorem coefficient_eq_original
    {N : Type*} [TopologicalSpace N] [ChartedSpace (NativeE A.dimension) N]
    (g : NativeMetricData A)
    (g₀ : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.SmoothMetric
      (n := A.dimension) N)
    (i : A.Chart) (a : N) (x : A.Model)
    (h : gram A g i =ᶠ[𝓝 x]
      KnotHolonomy.FullContracts20261013.CovariantSobolev.chartMetric g₀ a)
    (out j k : Fin A.dimension) :
    coefficient A g i x out j k =
      KnotHolonomy.FullContracts20261013.CovariantSobolev.christoffel g₀ a x out j k := by
  have he := h.eq_of_nhds
  have hd (r s : Fin A.dimension) :
      fderiv ℝ (fun y => gram A g i y r s) x =
        fderiv ℝ (fun y =>
          KnotHolonomy.FullContracts20261013.CovariantSobolev.chartMetric g₀ a y r s) x := by
    have hh : (fun y => gram A g i y r s) =ᶠ[𝓝 x]
        (fun y => KnotHolonomy.FullContracts20261013.CovariantSobolev.chartMetric g₀ a y r s) :=
      h.mono (fun _ hy => congrArg
        (fun B : Matrix (Fin A.dimension) (Fin A.dimension) ℝ => B r s) hy)
    exact hh.fderiv_eq
  simp only [coefficient, KnotHolonomy.FullContracts20261013.CovariantSobolev.christoffel,
    he, hd]

section Connection
variable (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

def withMetric (g : NativeMetricData A)
    (B : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i) :
    LocalConnectionCoefficients A V where
  coefficient := B
  christoffel := christoffel A g

theorem withMetric_christoffel_smooth (g : NativeMetricData A)
    (B : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i) (i : A.Chart) :
    ContDiffOn ℝ ∞ ((withMetric A V g B).christoffel i) (A.domain i) :=
  christoffel_smooth A g i

end Connection

#print axioms christoffel_smooth
#print axioms coefficient_eq_original

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeChristoffel
