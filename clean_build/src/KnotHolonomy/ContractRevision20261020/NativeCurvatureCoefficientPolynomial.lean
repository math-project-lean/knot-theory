import KnotHolonomy.ContractRevision20261020.NativeAdjointCoefficientCommutator
import KnotHolonomy.ContractRevision20261020.NativeCurvatureLpConvergence

/-! The actual original weighted curvature coefficients are the same reference
array plus one fixed continuous finite polynomial of the actual a and da arrays.
The preferred frame may vary with the point; its measurability is not assumed.
The required frame cancellation follows from literal unitary conjugation.
This removes curvature-difference measurability as a separate convergence input. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace ENNReal
  Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeCurvatureCoefficientPolynomial
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev
open NativeWeakCurvatureConstruction NativeMetricCoordinates NativeCurvatureLpConvergence
open NativeAdjointCoefficientCommutator
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {r : ℕ} (basis : Module.Basis (Fin r) ℝ AdjointModel)

/-- The literal coefficient polynomial of anti(da)+[a,a], including every
ordered tangent pair and the same fixed actual adjoint metric coordinates. -/
def coefficientPolynomial
    (a : EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r))
    (da : EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r)) :
    EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r) :=
  WithLp.toLp 2 fun index =>
    da index - da (index.1 ∘ Equiv.swap (0 : Fin 2) 1, index.2) +
      modelCoefficientCommutator basis
        (fun out => a ((fun _ : Fin 1 => index.1 0), out))
        (fun out => a ((fun _ : Fin 1 => index.1 1), out)) index.2

theorem coefficientPolynomial_continuous :
    Continuous (fun p : EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r) ×
      EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r) => coefficientPolynomial basis p.1 p.2) := by
  unfold coefficientPolynomial
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro index
  have h0 : Continuous (fun p : EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r) ×
      EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r) =>
      fun out => p.1 ((fun _ : Fin 1 => index.1 0), out)) := by fun_prop
  have h1 : Continuous (fun p : EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r) ×
      EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r) =>
      fun out => p.1 ((fun _ : Fin 1 => index.1 1), out)) := by fun_prop
  have hcomm := (modelCoefficientCommutator_continuous basis).comp (h0.prodMk h1)
  exact (by fun_prop : Continuous (fun p : EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r) ×
      EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r) =>
        p.2 index - p.2 (index.1 ∘ Equiv.swap (0 : Fin 2) 1, index.2))).add
    ((continuous_apply index.2).comp hcomm)

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- The same original polynomial evaluated on an arbitrary actual tangent tuple. -/
theorem actualWeakCurvature_tuple
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ v : Fin 2 → TangentSpace (𝓡 4) q,
      actualWeakCurvature E a da Fref q v =
        Fref q v + (da q v - da q (v ∘ Equiv.swap (0 : Fin 2) 1)) +
          actualCommutator (E.Fiber q)
            (a q (fun _ : Fin 1 => v 0)) (a q (fun _ : Fin 1 => v 1)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro v
  change Fref q v + (da q v - da q (v ∘ Equiv.swap (0 : Fin 2) 1)) +
    actualCommutator (E.Fiber q)
      (connectionLinear (E.Fiber q) (a q) (v 0))
      (connectionLinear (E.Fiber q) (a q) (v 1)) = _
  have hconst (X : TangentSpace (𝓡 4) q) : ![X] = (fun _ : Fin 1 => X) := by
    funext i
    fin_cases i
    rfl
  rw [connectionLinear_apply, connectionLinear_apply, hconst, hconst]

variable (g : ASDGeometry.Metric G)

/-- Every literal metric coefficient of the actual F equals the same Fref
coefficient plus the fixed polynomial in the actual a and da arrays. -/
theorem actualWeakCurvature_coefficient_formula
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    curvatureCoefficients E J g (actualWeakCurvature E a da Fref) q =
      curvatureCoefficients E J g Fref q +
        coefficientPolynomial KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis
          (ASDDomains.nativeTensorCoefficient E J g a q)
          (ASDDomains.nativeTensorCoefficient E J g da q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply PiLp.ext
  rintro ⟨index,out⟩
  simp only [curvatureCoefficients, ASDDomains.nativeTensorCoefficient,
    CovariantWeakSobolev.weightedTensor, coefficientPolynomial,
    PiLp.toLp_apply, PiLp.add_apply, one_mul,
    ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
  rw [actualWeakCurvature_tuple E a da Fref q]
  simp only [actualMetricFiberCoefficient_add, actualMetricFiberCoefficient_sub]
  rw [congrFun (nativeMetricFiberCoefficient_commutator
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis E J q
    (a q (fun _ : Fin 1 => metricFrame g q (index 0)))
    (a q (fun _ : Fin 1 => metricFrame g q (index 1)))) out]
  simp only [Function.comp_def]
  abel

/-- The reference array cancels exactly before any measurability argument. -/
theorem actualWeakCurvature_difference_coefficient_formula
    (a b : ASDAdjoint.CovariantTensor E 1) (da db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) :
    curvatureCoefficients E J g (actualWeakCurvature E a da Fref) -
        curvatureCoefficients E J g (actualWeakCurvature E b db Fref) =
      (fun q => coefficientPolynomial KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis
        (ASDDomains.nativeTensorCoefficient E J g a q)
        (ASDDomains.nativeTensorCoefficient E J g da q)) -
      (fun q => coefficientPolynomial KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis
        (ASDDomains.nativeTensorCoefficient E J g b q)
        (ASDDomains.nativeTensorCoefficient E J g db q)) := by
  funext q
  change curvatureCoefficients E J g (actualWeakCurvature E a da Fref) q -
    curvatureCoefficients E J g (actualWeakCurvature E b db Fref) q = _
  rw [actualWeakCurvature_coefficient_formula, actualWeakCurvature_coefficient_formula]
  simp only [Pi.sub_apply]
  abel

local instance nativeCurvaturePolynomialMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
variable (μ : ASDGeometry.VolumeMeasure G)

/-- The same actual curvature difference is measurable solely from its actual
one-form and first-jet arrays. No regularity of a moving frame is supplied. -/
theorem actualWeakCurvature_difference_aestronglyMeasurable
    (a b : ASDAdjoint.CovariantTensor E 1) (da db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E)
    (ha : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g a) μ)
    (hb : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g b) μ)
    (hda : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g da) μ)
    (hdb : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g db) μ) :
    AEStronglyMeasurable
      (curvatureCoefficients E J g (actualWeakCurvature E a da Fref) -
        curvatureCoefficients E J g (actualWeakCurvature E b db Fref)) μ := by
  rw [actualWeakCurvature_difference_coefficient_formula]
  exact (Continuous.comp_aestronglyMeasurable₂
    (coefficientPolynomial_continuous KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis)
    ha hda).sub (Continuous.comp_aestronglyMeasurable₂
      (coefficientPolynomial_continuous KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis)
      hb hdb)

theorem actualWeakCurvature_aestronglyMeasurable
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E)
    (ha : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g a) μ)
    (hda : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g da) μ)
    (hFref : AEStronglyMeasurable (curvatureCoefficients E J g Fref) μ) :
    AEStronglyMeasurable (curvatureCoefficients E J g (actualWeakCurvature E a da Fref)) μ := by
  rw [show curvatureCoefficients E J g (actualWeakCurvature E a da Fref) =
      curvatureCoefficients E J g Fref +
        (fun q => coefficientPolynomial KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis
          (ASDDomains.nativeTensorCoefficient E J g a q)
          (ASDDomains.nativeTensorCoefficient E J g da q)) by
    funext q
    exact actualWeakCurvature_coefficient_formula E J g a da Fref q]
  exact hFref.add (Continuous.comp_aestronglyMeasurable₂
    (coefficientPolynomial_continuous KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis)
    ha hda)

/-- The same-F L2 convergence consumer with curvature measurability now
derived from the actual polynomial identity, rather than assumed. -/
theorem actualWeakCurvature_L4_L2_tendsto {ι : Type*} {l : Filter ι}
    (a : ι → ASDAdjoint.CovariantTensor E 1) (b : ASDAdjoint.CovariantTensor E 1)
    (da : ι → ASDAdjoint.CovariantTensor E 2) (db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E)
    (ha : ∀ N, MemLp (ASDDomains.nativeTensorCoefficient E J g (a N)) 4 μ)
    (hb : MemLp (ASDDomains.nativeTensorCoefficient E J g b) 4 μ)
    (hda : ∀ N, MemLp (ASDDomains.nativeTensorCoefficient E J g (da N)) 2 μ)
    (hdb : MemLp (ASDDomains.nativeTensorCoefficient E J g db) 2 μ)
    (hconvA : Tendsto (fun N => eLpNorm
      (ASDDomains.nativeTensorCoefficient E J g (a N) -
        ASDDomains.nativeTensorCoefficient E J g b) 4 μ) l (𝓝 0))
    (hconvD : Tendsto (fun N => eLpNorm
      (ASDDomains.nativeTensorCoefficient E J g (da N) -
        ASDDomains.nativeTensorCoefficient E J g db) 2 μ) l (𝓝 0)) :
    Tendsto (fun N => eLpNorm
      (curvatureCoefficients E J g (actualWeakCurvature E (a N) (da N) Fref) -
        curvatureCoefficients E J g (actualWeakCurvature E b db Fref)) 2 μ) l (𝓝 0) := by
  exact actualWeakCurvature_eLpNorm_tendsto E J g μ a b da db Fref ha hb hda hdb
    (fun N => actualWeakCurvature_difference_aestronglyMeasurable E J g μ (a N) b (da N) db Fref
      (ha N).aestronglyMeasurable hb.aestronglyMeasurable
      (hda N).aestronglyMeasurable hdb.aestronglyMeasurable) hconvA hconvD

#print axioms actualWeakCurvature_coefficient_formula
#print axioms actualWeakCurvature_difference_aestronglyMeasurable
#print axioms actualWeakCurvature_L4_L2_tendsto

end KnotHolonomy.ContractRevision20261020.NativeCurvatureCoefficientPolynomial
