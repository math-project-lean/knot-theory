import KnotHolonomy.ProofExecution20261113.OriginalTheOddPartOfTheCompactCartanChargeHasZeroIntegral

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open Module
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private coefficient_readout from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private odd_norm_pair from KnotHolonomy.ProofExecution20261113.OriginalTheOddPartOfTheCompactCartanChargeHasZeroIntegral

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoSignedChargesOnDifferentAxesCancelInTheSameCompactTest

universe u

-- A rank-one map need only preserve the first axis. It is applied after
-- evaluating the two-form, so no smoothness of the chosen axes is needed.
private theorem axis_transport {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n j : V) (hn : ‖n‖ = 1) :
    ∃ L : V →ₗ[ℝ] V, ∀ a : ℝ, L (a • n) = a • j := by
  let L : V →ₗ[ℝ] V := (innerSL ℝ n).toLinearMap.smulRight j
  refine ⟨L, fun a => ?_⟩
  rw [map_smul]
  have h : L n = j := by
    change ⟪n,n⟫_ℝ • j = j
    rw [real_inner_self_eq_norm_sq, hn, one_pow, one_smul]
  rw [h]

-- This uses the actual inverse metric twice. The linear map on the
-- adjoint fiber leaves all four scalar indices and the volume unchanged.
private theorem hodge_transport {K : Representative} {disk : ImmersedDisk K}
    (W : Completion.Geometry disk) (g : ASDGeometry.Metric W)
    (q : ASDGeometry.Complement W) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →ₗ[ℝ] V) :
    letI := W.ambientCharts
    letI := W.ambientManifold
    ∀ A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] V,
    (∀ v, B v = L (A v)) →
    ∀ v, ASDGeometry.hodgeAt W g q B v = L (ASDGeometry.hodgeAt W g q A v) := by
  intro A B h v
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  have hraise (i j : Fin 4) :
      ASDGeometry.raisedCoefficient W g q B i j =
        L (ASDGeometry.raisedCoefficient W g q A i j) := by
    simp only [ASDGeometry.raisedCoefficient, map_sum, map_smul, h]
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, map_sum, map_smul, hraise]

private theorem axis_slot_norms {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n j : V) (hn : ‖n‖ = 1) (hj : ‖j‖ = 1)
    (x y d t : V)
    (hs : ∃ a b : ℝ, x = a • n ∧ y = a • j ∧ d = b • n ∧ t = b • j) :
    ‖x‖ = ‖y‖ ∧ ‖x + d‖ = ‖y + t‖ ∧ ‖x - d‖ = ‖y - t‖ := by
  obtain ⟨a,b,rfl,rfl,rfl,rfl⟩ := hs
  have h (r : ℝ) : ‖r • n‖ = ‖r • j‖ := by
    rw [norm_smul, norm_smul, hn, hj]
  refine ⟨h a, ?_, ?_⟩
  · rw [← add_smul, ← add_smul]
    exact h (a+b)
  · rw [← sub_smul, ← sub_smul]
    exact h (a-b)

private theorem polarize_matching_reads {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y d t : H)
    (hp : ‖x+d‖ ^ 2 = ‖y+t‖ ^ 2) (hm : ‖x-d‖ ^ 2 = ‖y-t‖ ^ 2) :
    ⟪x,d⟫_ℝ = ⟪y,t⟫_ℝ := by
  have hx := odd_norm_pair x d
  have hy := odd_norm_pair y t
  rw [hp, hm] at hx
  exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) (hx.symm.trans hy)

-- The disjunction concerns actual forms at one point. In the first
-- branch the first projected input vanishes, in the second the second.
private theorem cancel_projected_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f g c z d t pf pd pc pt : H)
    (hf : pf = 0) (hp : ⟪f,d⟫_ℝ = ⟪g,t⟫_ℝ)
    (h : (c = g ∧ pc = 0) ∨ (t = z ∧ pt = 0)) :
    (⟪f,d⟫_ℝ - 2 * ⟪pf,pd⟫_ℝ) - (⟪c,t⟫_ℝ - 2 * ⟪pc,pt⟫_ℝ) =
      ⟪g-c,z⟫_ℝ := by
  rw [hf, inner_zero_left, mul_zero, sub_zero, hp]
  rcases h with ⟨hc,hpc⟩ | ⟨ht,hpt⟩
  · rw [hc,hpc,inner_zero_left,mul_zero,sub_zero,sub_self,sub_self,inner_zero_left]
  · rw [ht,hpt,inner_zero_right,mul_zero,sub_zero,inner_sub_left]

private theorem integral_of_difference {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f c z : X → ℝ)
    (h : ∀ q, f q - c q = z q)
    (hf : Integrable f μ) (hf0 : (∫ q, f q ∂μ) = 0)
    (hc : Integrable c μ) (hc0 : (∫ q, c q ∂μ) = 0) :
    Integrable z μ ∧ (∫ q, z q ∂μ) = 0 := by
  have he : z = fun q => f q - c q := (funext h).symm
  rw [he]
  refine ⟨hf.sub hc, ?_⟩
  rw [integral_sub hf hc, hf0, hc0, sub_zero]

theorem two_signed_charges_on_different_axes_cancel_in_the_same_compact_test :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    ∀ (F G C Z D T : Two) (n j : ASDAdjoint.CovariantTensor E 0),
    (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
    plus F = 0 → plus Z = 0 →
    (∀ q (v : Fin 2 → Tan q), ∃ a b : ℝ,
      F q v = a • n q 0 ∧ G q v = a • j q 0 ∧
      D q v = b • n q 0 ∧ T q v = b • j q 0) →
    (∀ q, C q = G q ∨ T q = Z q) →
    let b := fun (A B : Two) (q : P) =>
      ⟪read A q, read B q⟫_ℝ - 2 * ⟪read (plus A) q, read (plus B) q⟫_ℝ
    plus G = 0 ∧
    (∀ q, ‖read F q‖ = ‖read G q‖ ∧
      ⟪read F q, read D q⟫_ℝ = ⟪read G q, read T q⟫_ℝ ∧
      b F D q - b C T q = ⟪read (G-C) q, read Z q⟫_ℝ) ∧
    (Integrable (b F D) μ → (∫ q, b F D q ∂μ) = 0 →
     Integrable (b C T) μ → (∫ q, b C T q ∂μ) = 0 →
     Integrable (fun q => ⟪read (G-C) q, read Z q⟫_ℝ) μ ∧
     (∫ q, ⟪read (G-C) q, read Z q⟫_ℝ ∂μ) = 0) := by
  intro K disk ν omega S W P μ E g Tan Two read plus F G C Z D T n j hunit hF hZ hslots hcover b
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ := originalFiberSmooth E
  let _ : MeasurableSpace P := borel P
  let J := S.adjoint
  let ad := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  let basis := ASDDomains.coefficientBasis
  let R := fun q : P => CFCMetricReadout.originalTensorReadout (V := V) (p := 2) ad g q basis
  have hread (F : Two) (q : P) :
      read F q = R q (F q).toContinuousMultilinearMap :=
    coefficient_readout E J g (fun p => (F p).toContinuousMultilinearMap) q
  have hadd (q : P) (A B : Two) : read (A+B) q = read A q + read B q := by
    rw [hread,hread,hread]
    exact map_add (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap
  have hsub (q : P) (A B : Two) : read (A-B) q = read A q - read B q := by
    rw [hread,hread,hread]
    exact map_sub (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap
  have hG : plus G = 0 := by
    funext q
    obtain ⟨L,hL⟩ := axis_transport (n q 0) (j q 0) (hunit q).1
    have he (v : Fin 2 → Tan q) : G q v = L (F q v) := by
      obtain ⟨a,_,ha,hg,_⟩ := hslots q v
      rw [ha,hg,hL]
    have hh := hodge_transport W g q L (F q) (G q) he
    apply ContinuousAlternatingMap.ext
    intro v
    have hmap : plus G q v = L (plus F q v) := by
      change (1/2 : ℝ) • (G q v + ASDGeometry.hodgeAt W g q (G q) v) =
        L ((1/2 : ℝ) • (F q v + ASDGeometry.hodgeAt W g q (F q) v))
      rw [he, hh, map_smul, map_add]
    rw [hmap,hF]
    change L 0 = 0
    exact map_zero L
  have hnorm (q : P) (A B : Two)
      (hab : ∀ v : Fin 2 → Tan q, ‖A q v‖ = ‖B q v‖) :
      ‖read A q‖ ^ 2 = ‖read B q‖ ^ 2 := by
    let e := CFCMetricReadout.originalMetricONB g q
    rw [hread,hread]
    unfold R
    rw [CFCMetricReadout.originalTensorReadout_norm_sq ad g q basis e,
      CFCMetricReadout.originalTensorReadout_norm_sq ad g q basis e]
    apply Finset.sum_congr rfl
    intro a _
    let v : Fin 2 → Tan q := fun i => (e (a i)).val
    change ‖A q v‖ ^ 2 = ‖B q v‖ ^ 2
    exact congrArg (fun r : ℝ => r ^ 2) (hab v)
  have hpair (q : P) :
      ‖read F q‖ = ‖read G q‖ ∧
      ⟪read F q, read D q⟫_ℝ = ⟪read G q, read T q⟫_ℝ := by
    have hs (v : Fin 2 → Tan q) :=
      axis_slot_norms (n q 0) (j q 0) (hunit q).1 (hunit q).2
        (F q v) (G q v) (D q v) (T q v) (hslots q v)
    have h0 := hnorm q F G (fun v => (hs v).1)
    have hp := hnorm q (F+D) (G+T) (fun v => (hs v).2.1)
    have hm := hnorm q (F-D) (G-T) (fun v => (hs v).2.2)
    rw [hadd,hadd] at hp
    rw [hsub,hsub] at hm
    exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h0,
      polarize_matching_reads _ _ _ _ hp hm⟩
  -- Local equalities need not extend from a point to a neighborhood.
  have hlocal (q : P) (A B : Two) (he : A q = B q) :
      read A q = read B q := by
    rw [hread,hread,he]
  have hzero (q : P) (A : Two) (ha : A q = 0) : read A q = 0 := by
    rw [hread,ha]
    change R q 0 = 0
    exact map_zero (R q)
  have hplus (q : P) (A B : Two) (he : A q = B q) (hb : plus B = 0) :
      read (plus A) q = 0 := by
    apply hzero
    change (1/2 : ℝ) • (A q + ASDGeometry.hodgeAt W g q (A q)) = 0
    rw [he]
    exact congrFun hb q
  have hcancel (q : P) :
      b F D q - b C T q = ⟪read (G-C) q, read Z q⟫_ℝ := by
    rw [hsub]
    apply cancel_projected_pair (read F q) (read G q) (read C q) (read Z q)
      (read D q) (read T q) (read (plus F) q) (read (plus D) q)
      (read (plus C) q) (read (plus T) q)
    · exact hzero q (plus F) (congrFun hF q)
    · exact (hpair q).2
    · rcases hcover q with hc | ht
      · exact Or.inl ⟨hlocal q C G hc, hplus q C G hc hG⟩
      · exact Or.inr ⟨hlocal q T Z ht, hplus q T Z ht hZ⟩
  refine ⟨hG, fun q => ⟨(hpair q).1,(hpair q).2,hcancel q⟩, ?_⟩
  exact integral_of_difference μ (b F D) (b C T)
    (fun q => ⟪read (G-C) q, read Z q⟫_ℝ) hcancel

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    ∀ (F G C Z D T : Two) (n j : ASDAdjoint.CovariantTensor E 0),
    (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
    plus F = 0 → plus Z = 0 →
    (∀ q (v : Fin 2 → Tan q), ∃ a b : ℝ,
      F q v = a • n q 0 ∧ G q v = a • j q 0 ∧
      D q v = b • n q 0 ∧ T q v = b • j q 0) →
    (∀ q, C q = G q ∨ T q = Z q) →
    let b := fun (A B : Two) (q : P) =>
      ⟪read A q, read B q⟫_ℝ - 2 * ⟪read (plus A) q, read (plus B) q⟫_ℝ
    plus G = 0 ∧
    (∀ q, ‖read F q‖ = ‖read G q‖ ∧
      ⟪read F q, read D q⟫_ℝ = ⟪read G q, read T q⟫_ℝ ∧
      b F D q - b C T q = ⟪read (G-C) q, read Z q⟫_ℝ) ∧
    (Integrable (b F D) μ → (∫ q, b F D q ∂μ) = 0 →
     Integrable (b C T) μ → (∫ q, b C T q ∂μ) = 0 →
     Integrable (fun q => ⟪read (G-C) q, read Z q⟫_ℝ) μ ∧
     (∫ q, ⟪read (G-C) q, read Z q⟫_ℝ ∂μ) = 0) := two_signed_charges_on_different_axes_cancel_in_the_same_compact_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoSignedChargesOnDifferentAxesCancelInTheSameCompactTest
