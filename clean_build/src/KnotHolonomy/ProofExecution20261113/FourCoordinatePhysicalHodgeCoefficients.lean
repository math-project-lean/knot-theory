import KnotHolonomy.FullContracts20261013.ASDGeometry
import KnotHolonomy.Dots.Development.ImmersedCobordism.RealCovectorWedge
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix

noncomputable section

open Set Filter Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Analysis.SU2AngularConnection
open scoped Topology Manifold Matrix Matrix.Norms.Elementwise BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B271:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b567a5afd42e_B271_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B271" then
    IO.FS.withFile "B271_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ

private def pairSign (k l : Fin 4) (j : Fin 6) : ℝ :=
  (if k = ASDGeometry.pairFirst j ∧ l = ASDGeometry.pairSecond j then 1 else 0) -
  (if k = ASDGeometry.pairSecond j ∧ l = ASDGeometry.pairFirst j then 1 else 0)

private def raisedWeight (g : Gram) (i : Fin 6) (k l : Fin 4) : ℝ :=
  (g⁻¹ (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) k) *
    (g⁻¹ (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) l)

def physicalHodgeCoefficient : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 6) (Fin 6) ℝ :=
  fun g i j => Real.sqrt g.det * ∑ k : Fin 4, ∑ l : Fin 4,
    raisedWeight g i k l * pairSign k l j

private theorem selected_pair_sign (i j : Fin 6) :
    pairSign (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) j =
      if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pairSign, ASDGeometry.pairFirst, ASDGeometry.pairSecond]

private theorem diagonal_double_sum (a b : Fin 4) (f : Fin 4 → Fin 4 → ℝ) :
    (∑ k : Fin 4, ∑ l : Fin 4,
      ((if a = k then 1 else 0) * (if b = l then 1 else 0)) * f k l) = f a b := by
  simp [ite_mul]

private theorem coefficient_at_one (i j : Fin 6) :
    physicalHodgeCoefficient (1 : Gram) i j =
      if j = ASDGeometry.complementaryPair i then 1 else 0 := by
  rw [physicalHodgeCoefficient, Matrix.det_one, Real.sqrt_one, one_mul]
  simp only [raisedWeight, inv_one, Matrix.one_apply]
  rw [diagonal_double_sum]
  exact selected_pair_sign (ASDGeometry.complementaryPair i) j

private theorem coefficients_continuous_at_one :
    ContinuousAt physicalHodgeCoefficient (1 : Gram) := by
  have hInverseReal : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : ℝ) := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hInverse : ContinuousAt (Inv.inv : Gram → Gram) (1 : Gram) :=
    continuousAt_matrix_inv (1 : Gram) (by simpa only [Matrix.det_one] using hInverseReal)
  have hEntry (k l : Fin 4) : ContinuousAt (fun g : Gram => g⁻¹ k l) (1 : Gram) := by
    have hEval : Continuous (fun g : Gram => g k l) := continuous_id.matrix_elem k l
    exact hEval.continuousAt.comp hInverse
  have hRoot : ContinuousAt (fun g : Gram => Real.sqrt g.det) (1 : Gram) :=
    Real.continuous_sqrt.continuousAt.comp continuous_id.matrix_det.continuousAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  change ContinuousAt (fun g : Gram => Real.sqrt g.det *
    ∑ k : Fin 4, ∑ l : Fin 4, raisedWeight g i k l * pairSign k l j) (1 : Gram)
  apply hRoot.mul
  apply tendsto_finsetSum Finset.univ
  intro k _
  apply tendsto_finsetSum Finset.univ
  intro l _
  exact ((hEntry (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) k).mul
    (hEntry (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) l)).mul
      continuousAt_const

run_cmd recordBoundary "EXACT_COEFFICIENT_MATRIX_AND_CONTINUITY_END"

theorem physicalHodgeCoefficient_exact :
    let G4 := Matrix (Fin 4) (Fin 4) ℝ;
    (∀ (g : G4) (i j : Fin 6),
      physicalHodgeCoefficient g i j =
        Real.sqrt g.det *
          ∑ k : Fin 4, ∑ l : Fin 4,
            (g⁻¹ (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) k) *
            (g⁻¹ (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) l) *
            ((if k = ASDGeometry.pairFirst j ∧ l = ASDGeometry.pairSecond j then 1 else 0) -
              (if k = ASDGeometry.pairSecond j ∧ l = ASDGeometry.pairFirst j then 1 else 0))) ∧
    (∀ i j : Fin 6,
      physicalHodgeCoefficient (1 : G4) i j = if j = ASDGeometry.complementaryPair i then 1 else 0) ∧
    ContinuousAt physicalHodgeCoefficient (1 : G4) := by
  dsimp only
  exact ⟨fun _ _ _ => rfl, coefficient_at_one, coefficients_continuous_at_one⟩

run_cmd recordBoundary "EUCLIDEAN_POSITIVE_COMPLEMENT_PERMUTATION_END"

private theorem covector_on_tangentFrame {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (q : ASDGeometry.Complement G) (i j : Fin 4) :
    ASDGeometry.tangentCovector G q i (ASDGeometry.tangentFrame G q j) =
      if i = j then 1 else 0 := by
  change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)
    (ASDGeometry.tangentCoordinates G q ((ASDGeometry.tangentCoordinates G q).symm
      (EuclideanSpace.basisFun (Fin 4) ℝ j))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j

private theorem indicator_product (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 1 else 0 : ℝ) * (if Q then 1 else 0 : ℝ)) =
      if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem twoFormBasis_on_pair {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (q : ASDGeometry.Complement G)
    (j : Fin 6) (k l : Fin 4) :
    ASDGeometry.twoFormBasis G q j ![ASDGeometry.tangentFrame G q k,
      ASDGeometry.tangentFrame G q l] = pairSign k l j := by
  let α := ASDGeometry.tangentCovector G q (ASDGeometry.pairFirst j)
  let β := ASDGeometry.tangentCovector G q (ASDGeometry.pairSecond j)
  let v := ASDGeometry.tangentFrame G q
  have hWedge :
      realCovectorWedge α β ![v k, v l] = α (v k) * β (v l) - α (v l) * β (v k) := by
    change Complex.orthonormalBasisOneI.toBasis.det
      (fun a : Fin 2 => (α (![v k, v l] a) : ℂ) + Complex.I * (β (![v k, v l] a) : ℂ)) = _
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.mul_re, Complex.mul_im]
  change realCovectorWedge α β ![v k, v l] = _
  rw [hWedge]
  dsimp only [α, β, v]
  simp only [covector_on_tangentFrame, indicator_product]
  simp only [pairSign, eq_comm, and_comm]

private theorem alternating_pair_zero {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (A : V [⋀^Fin 2]→L[ℝ] F) (v : V) :
    A ![v, v] = 0 :=
  A.toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := 1)
    (by simp) (by decide)

private theorem alternating_pair_swap {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (A : V [⋀^Fin 2]→L[ℝ] F) (v w : V) :
    A ![w, v] = -A ![v, w] := by
  have hSwap : (![v, w] ∘ Equiv.swap (0 : Fin 2) 1) = ![w, v] := by
    funext i
    fin_cases i <;> simp
  change A.toAlternatingMap ![w, v] = -A.toAlternatingMap ![v, w]
  simpa only [hSwap] using
    A.toAlternatingMap.map_swap ![v, w] (show (0 : Fin 2) ≠ 1 by decide)

private theorem alternating_pair_expansion {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (A : V [⋀^Fin 2]→L[ℝ] F) (v : Fin 4 → V) (k l : Fin 4) :
    A ![v k, v l] = ∑ j : Fin 6, pairSign k l j •
      A ![v (ASDGeometry.pairFirst j), v (ASDGeometry.pairSecond j)] := by
  fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_succ, pairSign, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
      zero_smul, one_smul, neg_smul]
  all_goals first
    | exact alternating_pair_zero A _
    | exact alternating_pair_swap A _ _

private theorem distribute_raised_coefficients {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (s : ℝ) (w : Fin 4 → Fin 4 → ℝ) (f : Fin 6 → F) :
    s • (∑ k : Fin 4, ∑ l : Fin 4, w k l • (∑ j : Fin 6, pairSign k l j • f j)) =
      ∑ j : Fin 6, (s * ∑ k : Fin 4, ∑ l : Fin 4, w k l * pairSign k l j) • f j := by
  let term (k l : Fin 4) (j : Fin 6) := (w k l * pairSign k l j) • f j
  calc
    _ = s • (∑ k : Fin 4, ∑ l : Fin 4, ∑ j : Fin 6, term k l j) := by
      simp only [Finset.smul_sum, smul_smul, term]
    _ = s • (∑ j : Fin 6, ∑ k : Fin 4, ∑ l : Fin 4, term k l j) := by
      congr 1
      calc
        _ = ∑ k : Fin 4, ∑ j : Fin 6, ∑ l : Fin 4, term k l j :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [term, ← Finset.sum_smul, smul_smul]

run_cmd recordBoundary "ORIGINAL_COVECTOR_BASIS_AND_SIGNED_ALT_TABLE_END"

theorem matrixHodge_eq_physicalHodgeCoefficient_of_positive :
    ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
      (g : ASDGeometry.Metric G) (A : ASDGeometry.MatrixTwoForm G) (q : ASDGeometry.Complement G),
      0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) →
      ∀ i : Fin 6,
        let pair := fun j : Fin 6 =>
          ![ASDGeometry.tangentFrame G q (ASDGeometry.pairFirst j),
            ASDGeometry.tangentFrame G q (ASDGeometry.pairSecond j)];
        ASDGeometry.matrixHodge G g A q (pair i) =
          ∑ j : Fin 6, physicalHodgeCoefficient (ASDGeometry.metricGram G g q) i j • A q (pair j) := by
  classical
  intro K d G g A q hPositive i
  let frame := ASDGeometry.tangentFrame G q
  let pair (j : Fin 6) := ![frame (ASDGeometry.pairFirst j), frame (ASDGeometry.pairSecond j)]
  let c := Real.sqrt (ASDGeometry.metricGram G g q).det
  let weight := raisedWeight (ASDGeometry.metricGram G g q) i
  have hVolume : ASDGeometry.volumeCoefficient G g q = c := by
    simp only [ASDGeometry.volumeCoefficient, if_pos hPositive, one_mul, c]
  have hBasis (j : Fin 6) :
      ASDGeometry.twoFormBasis G q j (pair i) = if j = i then 1 else 0 :=
    (twoFormBasis_on_pair G q j (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i)).trans
      (selected_pair_sign i j)
  have hHodge :
      ASDGeometry.matrixHodge G g A q (pair i) =
        c • ASDGeometry.raisedCoefficient G g q (A q)
          (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) := by
    unfold ASDGeometry.matrixHodge ASDGeometry.hodgeAt
    simp [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
      hBasis, hVolume, ite_smul]
  change ASDGeometry.matrixHodge G g A q (pair i) =
    ∑ j : Fin 6, physicalHodgeCoefficient (ASDGeometry.metricGram G g q) i j • A q (pair j)
  calc
    _ = c • (∑ k : Fin 4, ∑ l : Fin 4, weight k l • A q ![frame k, frame l]) := hHodge
    _ = c • (∑ k : Fin 4, ∑ l : Fin 4, weight k l •
        (∑ j : Fin 6, pairSign k l j • A q (pair j))) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      exact congrArg (fun z : Matrix2 => weight k l • z)
        (alternating_pair_expansion (A q) frame k l)
    _ = _ := distribute_raised_coefficients c weight (fun j => A q (pair j))

run_cmd recordBoundary "ORIGINAL_POSITIVE_MATRIX_HODGE_VALUES_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

set_option linter.ambiguousOpen false
