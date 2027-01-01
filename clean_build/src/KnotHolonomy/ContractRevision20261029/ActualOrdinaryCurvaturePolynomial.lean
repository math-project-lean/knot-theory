import KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartCoefficients
import KnotHolonomy.ContractRevision20261020.NativeUniformCommutatorBound

/-! The exact original curvature polynomial in an actual ordinary chart.
The fixed adjoint trivialization preserves the original commutator. The
normalization is R + (Da_ij - Da_ji) + [a_i,a_j], without an extra factor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryCurvaturePolynomial
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeUniformCommutatorBound
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartCoefficients

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem ordinaryTensorCoefficient_contDiffOn {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle p)
    (index : Fin p → Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    SmoothTensor AdjointModel T →
    ContDiffOn ℝ ∞ (ordinaryTensorCoefficient S q T index)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  have hs : ContDiffOn ℝ ∞
      (fun z => ∑ out, tensorCoefficient AdjointModel b T q index out z • b out)
      (chartDomain (n := 4) AdjointModel (V := Fiber S.bundle) q) :=
    ContDiffOn.sum (fun out _ =>
      (nativeSmoothTensorCoefficient_contDiffOn AdjointModel b T hT q index out).smul contDiffOn_const)
  apply hs.congr
  intro z hz
  calc
    ordinaryTensorCoefficient S q T index z =
        ∑ out, b.repr (ordinaryTensorCoefficient S q T index z) out • b out :=
      (b.sum_repr _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro out _
      rw [ordinaryTensorCoefficient_repr S q T index out z hz]

theorem ordinaryWeakCurvature_polynomial
    (q : ASDGeometry.Complement S.completion)
    (a : CovariantTensor S.bundle 1) (da : CovariantTensor S.bundle 2)
    (R : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm S.bundle)
    (z : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q → ∀ i j : Fin 4,
    ordinaryTensorCoefficient S q (fun x => (actualWeakCurvature S.bundle a da R x).toContinuousMultilinearMap)
      ![i,j] z =
    ordinaryTensorCoefficient S q (fun x => (R x).toContinuousMultilinearMap) ![i,j] z +
      (ordinaryTensorCoefficient S q da ![i,j] z - ordinaryTensorCoefficient S q da ![j,i] z) +
      actualCommutator SU2Model (ordinaryTensorCoefficient S q a (fun _ => i) z)
        (ordinaryTensorCoefficient S q a (fun _ => j) z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hz i j
  let x := (extChartAt (𝓡 4) q).symm z
  let e := trivializationAt AdjointModel (Fiber S.bundle) q
  let I := e.continuousLinearEquivAt ℝ x hz.2
  let L := (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ x
  let v := fun l => L (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hT {p : ℕ} (T : CovariantTensor S.bundle p) (idx : Fin p → Fin 4) :
      ordinaryTensorCoefficient S q T idx z = I (T x (fun l => v (idx l))) := by
    change e.continuousLinearMapAt ℝ x (T x (fun l => v (idx l))) = I (T x (fun l => v (idx l)))
    simp only [I, Trivialization.coe_continuousLinearEquivAt_eq]
  have hslots (r s : Fin 4) : (fun l : Fin 2 => v (![r,s] l)) = ![v r,v s] := by
    funext l
    fin_cases l <;> rfl
  have hslot (r : Fin 4) : (fun _ : Fin 1 => v r) = ![v r] := by
    funext l
    fin_cases l
    rfl
  simp only [hT, hslots, hslot]
  change I (actualWeakCurvature S.bundle a da R x ![v i,v j]) =
    I (R x ![v i,v j]) + (I (da x ![v i,v j])-I (da x ![v j,v i])) +
      actualCommutator SU2Model (I (a x ![v i])) (I (a x ![v j]))
  simp only [actualWeakCurvature, ContinuousAlternatingMap.add_apply,
    antisymmetricDerivative_apply, connectionCommutator_apply, map_add, map_sub]
  rw [chart_actualCommutator S.bundle S.adjoint q x hz.2]

def coreOrdinaryQuadraticCoefficient (q : ASDGeometry.Complement S.completion) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) (i j : Fin 4) (z : Model 4) : AdjointModel :=
  actualCommutator SU2Model (coreOrdinaryOneCoefficient S q k a i z) (coreOrdinaryOneCoefficient S q k a j z)

def ordinaryQuadraticCoefficient (hS : S.GeometryConditions) (q : ASDGeometry.Complement S.completion)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (i j : Fin 4) (z : Model 4) : AdjointModel :=
  actualCommutator SU2Model (ordinaryOneCoefficient S hS q u i z) (ordinaryOneCoefficient S hS q u j z)

theorem coreOrdinaryCurvatureCoefficient_polynomial (q : ASDGeometry.Complement S.completion) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) (z : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q → ∀ i j,
    coreOrdinaryCurvatureCoefficient S q k a u i j z = ordinaryReferenceCoefficient S q u i j z +
      (coreOrdinaryFirstCoefficient S q k a i j z-coreOrdinaryFirstCoefficient S q k a j i z) +
      coreOrdinaryQuadraticCoefficient S q k a i j z :=
  ordinaryWeakCurvature_polynomial S q a.val.val (coreOrdinaryTensorJet S 1 k a 1) (referenceCurvature S u) z

theorem ordinaryCurvatureCoefficient_polynomial (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) (z : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q → ∀ i j,
    ordinaryCurvatureCoefficient S hS q u i j z = ordinaryReferenceCoefficient S q u i j z +
      (ordinaryFirstCoefficient S hS q u.val i j z-ordinaryFirstCoefficient S hS q u.val j i z) +
      ordinaryQuadraticCoefficient S hS q u.val i j z :=
  ordinaryWeakCurvature_polynomial S q (canonicalBackground S hS u.val)
    (canonicalDerivative S hS u.val) (referenceCurvature S u) z

#print axioms ordinaryWeakCurvature_polynomial
#print axioms ordinaryTensorCoefficient_contDiffOn
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryCurvaturePolynomial
