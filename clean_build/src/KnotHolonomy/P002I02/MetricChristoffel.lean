import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG37

/-!
The Christoffel formula of the SAME native chart metric. Its full-chart
smoothness is derived from the metric and its positive inverse Gram matrix;
no smoothness of a selected orthonormal frame or of a free Christoffel field
is an assumption. Identification with the original S metric and the actual
all-arrow transformation law remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set
open scoped Topology ContDiff BigOperators MatrixOrder

namespace KnotHolonomy.P002I02
open ContractRevision20261117.SourceForward0306
open ContractRevision20261109.SourcePositiveMetricGram

universe u
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  (g : NativeMetricData A)

abbrev nativeCoordinateBasis := EuclideanSpace.basisFun (Fin A.dimension) ℝ

def nativeCoordinateGram (i : A.Chart) (x : A.Model) :
    Matrix (Fin A.dimension) (Fin A.dimension) ℝ :=
  metricGram (nativeCoordinateBasis (A := A)).toBasis (g.tensor i x)

def metricChristoffelSymbol (i : A.Chart) (x : A.Model)
    (out j k : Fin A.dimension) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin A.dimension, (nativeCoordinateGram g i x)⁻¹ out l *
    (fderiv ℝ (fun y => nativeCoordinateGram g i y l k) x
        (nativeCoordinateBasis (A := A) j) +
     fderiv ℝ (fun y => nativeCoordinateGram g i y j l) x
        (nativeCoordinateBasis (A := A) k) -
     fderiv ℝ (fun y => nativeCoordinateGram g i y j k) x
        (nativeCoordinateBasis (A := A) l))

theorem nativeCoordinateGramEntry_smooth (i : A.Chart) (j k : Fin A.dimension) :
    ContDiffOn ℝ ∞ (fun x => nativeCoordinateGram g i x j k) (A.domain i) :=
  Geometry.GG37.nativeGramEntry_smooth A g i j k

theorem nativeCoordinateInverseGramEntry_smooth (i : A.Chart)
    (j k : Fin A.dimension) :
    ContDiffOn ℝ ∞ (fun x => (nativeCoordinateGram g i x)⁻¹ j k) (A.domain i) :=
  Geometry.GG37.nativeInverseGramEntry_smooth A g i j k

theorem nativeCoordinateGramDerivative_smooth (i : A.Chart)
    (j k l : Fin A.dimension) :
    ContDiffOn ℝ ∞
      (fun x => fderiv ℝ (fun y => nativeCoordinateGram g i y j k) x
        (nativeCoordinateBasis (A := A) l)) (A.domain i) :=
  ((nativeCoordinateGramEntry_smooth g i j k).fderiv_of_isOpen (m := ∞)
    (A.domain_open i) (by simp)).clm_apply contDiffOn_const

theorem metricChristoffelSymbol_smooth (i : A.Chart)
    (out j k : Fin A.dimension) :
    ContDiffOn ℝ ∞ (fun x => metricChristoffelSymbol g i x out j k) (A.domain i) := by
  have hi (l : Fin A.dimension) := nativeCoordinateInverseGramEntry_smooth g i out l
  have hd (a b c : Fin A.dimension) := nativeCoordinateGramDerivative_smooth g i a b c
  unfold metricChristoffelSymbol
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro l _
  exact (hi l).mul (((hd l k j).add (hd j l k)).sub (hd j k l))

theorem nativeCoordinateGramDerivative_symmetric (i : A.Chart)
    (x : A.Model) (hx : x ∈ A.domain i) (j k : Fin A.dimension) :
    fderiv ℝ (fun y => nativeCoordinateGram g i y j k) x =
      fderiv ℝ (fun y => nativeCoordinateGram g i y k j) x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
  exact g.symmetric i y hy _ _

theorem metricChristoffelSymbol_symmetric (i : A.Chart)
    (x : A.Model) (hx : x ∈ A.domain i) (out j k : Fin A.dimension) :
    metricChristoffelSymbol g i x out j k =
      metricChristoffelSymbol g i x out k j := by
  unfold metricChristoffelSymbol
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [nativeCoordinateGramDerivative_symmetric g i x hx l k,
    nativeCoordinateGramDerivative_symmetric g i x hx j l,
    nativeCoordinateGramDerivative_symmetric g i x hx j k]
  ring

def nativeCoordinateFunctional (j : Fin A.dimension) : A.Model →L[ℝ] ℝ :=
  ((nativeCoordinateBasis (A := A)).toBasis.coord j).toContinuousLinearMap

def elementaryChristoffel (out j k : Fin A.dimension) :
    A.Model →L[ℝ] A.Model →L[ℝ] A.Model :=
  (nativeCoordinateFunctional (A := A) j).smulRight
    ((nativeCoordinateFunctional (A := A) k).smulRight
      (nativeCoordinateBasis (A := A) out))

/-- The metric's actual bilinear Christoffel coefficient, reconstructed from
its fixed coordinate formula, with derivative direction as the first slot. -/
def metricChristoffel (i : A.Chart) (x : A.Model) :
    A.Model →L[ℝ] A.Model →L[ℝ] A.Model :=
  ∑ out : Fin A.dimension, ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
    metricChristoffelSymbol g i x out j k • elementaryChristoffel out j k

theorem metricChristoffel_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (metricChristoffel g i) (A.domain i) := by
  have hs (out j k : Fin A.dimension) := metricChristoffelSymbol_smooth g i out j k
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  simp only [metricChristoffel, sum_apply, smul_apply]
  apply ContDiffOn.sum
  intro out _
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro k _
  exact (hs out j k).smul (contDiffOn_const (c := elementaryChristoffel out j k u v))

theorem metricChristoffel_apply (i : A.Chart) (x u v : A.Model) :
    metricChristoffel g i x u v =
      ∑ out : Fin A.dimension, ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
        (metricChristoffelSymbol g i x out j k *
          nativeCoordinateFunctional j u * nativeCoordinateFunctional k v) •
            nativeCoordinateBasis out := by
  simp only [metricChristoffel, sum_apply,
    smul_apply, elementaryChristoffel,
    ContinuousLinearMap.smulRight_apply, smul_smul, mul_assoc]

end KnotHolonomy.P002I02
