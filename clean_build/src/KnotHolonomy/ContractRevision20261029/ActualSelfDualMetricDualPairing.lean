import KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget

/-! Exact ordered-tensor duality for the original selfdual target.
The metric-dual wedge and original half-Hodge projection extract TWICE
the original two-form value. No orthonormality of the two tested vectors
and no regularity of the rough target is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra
open KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def orderedTwoPairing (A B : V [⋀^Fin 2]→L[ℝ] W) (e : Fin 4 → V) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (A ![e i,e j]) (B ![e i,e j])

theorem orderedTwoPairing_coefficients
    (A B : V [⋀^Fin 2]→L[ℝ] W) (e : Fin 4 → V) :
    orderedTwoPairing A B e =
      2 * ∑ k : Fin 6, inner ℝ (actualTwoFormFrameCoefficient A e k) (actualTwoFormFrameCoefficient B e k) := by
  have hA10 := actualTwoForm_swap A (e 0) (e 1)
  have hA20 := actualTwoForm_swap A (e 0) (e 2)
  have hA30 := actualTwoForm_swap A (e 0) (e 3)
  have hA32 := actualTwoForm_swap A (e 2) (e 3)
  have hA13 := actualTwoForm_swap A (e 3) (e 1)
  have hA21 := actualTwoForm_swap A (e 1) (e 2)
  have hB10 := actualTwoForm_swap B (e 0) (e 1)
  have hB20 := actualTwoForm_swap B (e 0) (e 2)
  have hB30 := actualTwoForm_swap B (e 0) (e 3)
  have hB32 := actualTwoForm_swap B (e 2) (e 3)
  have hB13 := actualTwoForm_swap B (e 3) (e 1)
  have hB21 := actualTwoForm_swap B (e 1) (e 2)
  simp [orderedTwoPairing,actualTwoFormFrameCoefficient,ASDGeometry.pairFirst,ASDGeometry.pairSecond,
    Fin.sum_univ_succ,actualTwoForm_same,hA10,hA20,hA30,hA32,hA13,hA21,hB10,hB20,hB30,hB32,hB13,hB21]
  ring

theorem orderedTwoPairing_half_add
    (A B C : V [⋀^Fin 2]→L[ℝ] W) (e : Fin 4 → V) :
    orderedTwoPairing A ((1/2 : ℝ) • (B+C)) e =
      (orderedTwoPairing A B e + orderedTwoPairing A C e)/2 := by
  simp only [orderedTwoPairing,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply,
    real_inner_smul_right,inner_add_right,mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem alternatingArray_wedge_pairing {n : ℕ}
    (M : Fin n → Fin n → W) (hM : ∀ i j, M j i = -M i j)
    (a b : Fin n → ℝ) (xi : W) :
    (∑ i : Fin n, ∑ j : Fin n, (a i*b j-a j*b i)*inner ℝ (M i j) xi) =
      2*inner ℝ (∑ i : Fin n, ∑ j : Fin n, (a i*b j) • M i j) xi := by
  have hs : (∑ i : Fin n, ∑ j : Fin n, (a j*b i)*inner ℝ (M i j) xi) =
      -(∑ i : Fin n, ∑ j : Fin n, (a i*b j)*inner ℝ (M i j) xi) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, -((a i*b j)*inner ℝ (M i j) xi) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hM i j,inner_neg_left]
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  simp only [sub_mul,Finset.sum_sub_distrib,sum_inner,real_inner_smul_left]
  rw [hs]
  ring

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)

/-- Self-adjointness is derived from the original signed complementary
pair formula in the original metric frame. -/
theorem actualHodgeAt_orderedPairing_selfAdjoint
    (q : ASDGeometry.Complement G)
    (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W) :
    orderedTwoPairing A (ASDGeometry.hodgeAt G g q B) (metricFrame g q) =
      orderedTwoPairing (ASDGeometry.hodgeAt G g q A) B (metricFrame g q) := by
  rw [orderedTwoPairing_coefficients,orderedTwoPairing_coefficients,
    nativeHodgeAt_metricCoefficients,nativeHodgeAt_metricCoefficients]
  simp [actualTwoFormCoefficientHodge,Fin.sum_univ_succ,ASDGeometry.complementaryPair,
    real_inner_smul_right,real_inner_smul_left]
  ring

theorem actualSelfDualProjection_pairing
    (q : ASDGeometry.Complement G)
    (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (hA : ASDGeometry.hodgeAt G g q A = A) :
    orderedTwoPairing A ((1/2 : ℝ) • (B+ASDGeometry.hodgeAt G g q B)) (metricFrame g q) =
      orderedTwoPairing A B (metricFrame g q) := by
  rw [orderedTwoPairing_half_add,actualHodgeAt_orderedPairing_selfAdjoint,hA]
  ring

def actualMetricDualWedge (q : ASDGeometry.Complement G)
    (v w : TangentSpace (𝓡 4) q) (xi : W) :
    TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (realCovectorWedge (g.tensor q v) (g.tensor q w)).smulRight xi

/-- No orthogonality restriction on v,w: the literal metric dual and
complete ordered tensor sum extract the actual alternating value. -/
theorem actualMetricDualWedge_pairing
    (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (v w : TangentSpace (𝓡 4) q) (xi : W) :
    orderedTwoPairing A (actualMetricDualWedge G g q v w xi) (metricFrame g q) =
      2 * inner ℝ (A ![v,w]) xi := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := metricFrame g q
  let a := (actualMetricBasis g q).repr v
  let b := (actualMetricBasis g q).repr w
  have hv : (∑ i : Fin 4, a i • e i) = v := by
    simpa only [a,e,actualMetricBasis_apply] using (actualMetricBasis g q).sum_repr v
  have hw : (∑ i : Fin 4, b i • e i) = w := by
    simpa only [b,e,actualMetricBasis_apply] using (actualMetricBasis g q).sum_repr w
  have hval : A ![v,w] = ∑ i : Fin 4, ∑ j : Fin 4, (a i*b j) • A ![e i,e j] := by
    rw [← hv,← hw]
    exact twoSlot_sum _ _ A.toContinuousMultilinearMap.toMultilinearMap a b e
  have hpair (x : TangentSpace (𝓡 4) q) (i : Fin 4) :
      g.tensor q x (e i) = (actualMetricBasis g q).repr x i := by
    rw [g.symmetric]
    exact actualMetricFrame_pairing_eq_repr g q x i
  have hd (i j : Fin 4) : actualMetricDualWedge G g q v w xi ![e i,e j] =
      (a i*b j-a j*b i) • xi := by
    simp only [actualMetricDualWedge,ContinuousAlternatingMap.smulRight_apply,realCovectorWedge_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,hpair]
    simp only [a,b,mul_comm]
  change (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (A ![e i,e j])
    (actualMetricDualWedge G g q v w xi ![e i,e j])) = _
  simp only [hd,real_inner_smul_right,hval]
  exact alternatingArray_wedge_pairing (fun i j => A ![e i,e j])
    (fun i j => actualTwoForm_swap A (e i) (e j)) a b xi

def actualSelfDualMetricDualWedge (q : ASDGeometry.Complement G)
    (v w : TangentSpace (𝓡 4) q) (xi : W) :
    TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W :=
  (1/2 : ℝ) • (actualMetricDualWedge G g q v w xi +
    ASDGeometry.hodgeAt G g q (actualMetricDualWedge G g q v w xi))

theorem actualSelfDualMetricDualWedge_pairing
    (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (hA : ASDGeometry.hodgeAt G g q A = A)
    (v w : TangentSpace (𝓡 4) q) (xi : W) :
    orderedTwoPairing A (actualSelfDualMetricDualWedge G g q v w xi) (metricFrame g q) =
      2 * inner ℝ (A ![v,w]) xi := by
  rw [actualSelfDualMetricDualWedge,actualSelfDualProjection_pairing G g q A _ hA,
    actualMetricDualWedge_pairing]

#print axioms actualHodgeAt_orderedPairing_selfAdjoint
#print axioms actualMetricDualWedge_pairing
#print axioms actualSelfDualMetricDualWedge_pairing
end KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing
end
