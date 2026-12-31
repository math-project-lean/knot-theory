import KnotHolonomy.ProofExecution20261113.S4SameNativeFundamentalConnectionPreservesSU2
import KnotHolonomy.ProofExecution20261113.S4SameReconstructedRoundASD
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section
open Set Function Manifold Bundle Matrix KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead curvatureRow)
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise Bundle InnerProductSpace BigOperators
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereConnectionKeepsItsSameMetricDeterminantAndASD

def ExpectedSameChartPhysicalFieldsSupplyTheNativeRows : Prop :=
  let X := S4StereographicMetric.S4;
  let E := S4StereographicMetric.E4;
  let I := 𝓘(ℝ, E);
  let M := Matrix (Fin 2) (Fin 2) ℂ;
  let V := OriginalUnitBallDilationPreservesItsActualFormFiberNorms.V;
  let coord := fun (i : Bool) (p : X) =>
    if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p;
  let b := S4StereographicMetric.basis;
  ∀ (domain : Bool → Set E) (C : Bool → Fin 4 → E → V)
      (a : Bool → Fin 2 → Fin 2 → (p : X) → TangentSpace I p →L[ℝ] ℂ),
    (∀ i, IsOpen (domain i)) →
    (∀ i k, ContDiffOn ℝ ∞ (C i k) (domain i)) →
    (∀ i x, x ∈ domain i → ∀ q : Fin 6,
      let F := fun j k => curvatureRow (fun l => C i l x)
        (fun j l => fderiv ℝ (C i l) x (b j)) j k;
      F (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q) +
        F (ASDGeometry.pairFirst (ASDGeometry.complementaryPair q))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair q)) = 0) →
    let form := fun i (p : X) (v : TangentSpace I p) => Matrix.of (fun j k => a i j k p v);
    (∀ i p v, p ∈ S4StereographicMetric.sphereMap i '' domain i →
      form i p v = ∑ k : Fin 4,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coord i p) (mfderiv I 𝓘(ℝ,E) (coord i) p v)) k • matrixRead (C i k (coord i p))) →
    let pull := fun i j (x : E) =>
      form i (S4StereographicMetric.sphereMap i x) (S4StereographicMetric.nativeTangent i x (b j));
    let Fpull := fun i (q : Fin 6) x =>
      let j := ASDGeometry.pairFirst q;
      let k := ASDGeometry.pairSecond q;
      fderiv ℝ (pull i k) x (b j) - fderiv ℝ (pull i j) x (b k) +
        pull i j x * pull i k x - pull i k x * pull i j x;
    (∀ i p v, p ∈ S4StereographicMetric.sphereMap i '' domain i →
      (form i p v).conjTranspose + form i p v = 0 ∧ Matrix.trace (form i p v) = 0) ∧
    (∀ i j x, x ∈ domain i → pull i j x = matrixRead (C i j x)) ∧
    (∀ i x q, x ∈ domain i →
      Fpull i q x =
        matrixRead (curvatureRow (fun l => C i l x)
          (fun j l => fderiv ℝ (C i l) x (b j)) (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q))) ∧
    (∀ i x q, x ∈ domain i → Fpull i q x + Fpull i (ASDGeometry.complementaryPair q) x = (0 : M))

def ExpectedSameRemovedSphereConnectionPreservesHermitianDeterminantAndASD : Prop :=
  let X := S4StereographicMetric.S4;
  let E := S4StereographicMetric.E4;
  let I := 𝓘(ℝ, E);
  let F := ASDSectors.SU2Model;
  let V := OriginalUnitBallDilationPreservesItsActualFormFiberNorms.V;
  let SU2 := KnotHolonomy.Analysis.SU2BoundaryPlane.SU2;
  let coord := fun (i : Bool) (p : X) =>
    if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p;
  let b := S4StereographicMetric.basis;
  ∀ (N : ASDSectors.NativeSU2Bundle.{0} X) (Z : VectorBundleCore ℝ X F Bool)
      (sm : Z.IsContMDiff I ∞) (g : Bool → Bool → X → SU2)
      (domain : Bool → Set E) (C : Bool → Fin 4 → E → V)
      (a : Bool → Fin 2 → Fin 2 → (p : X) → TangentSpace I p →L[ℝ] ℂ)
      (Δ : F [⋀^Fin 2]→L[ℂ] ℂ) (A : CovariantDerivative I F N.Fiber)
      (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
      (hC : ∀ (f : X → ℂ) (σ : (p : X) → N.Fiber p),
        ContMDiff I 𝓘(ℝ,ℂ) ∞ f →
        ContMDiff I (I.prod 𝓘(ℝ,F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (σ p)) →
        ∀ (p : X) (v : TangentSpace I p),
          A (fun q => f q • σ q) p v = f p • A σ p v + (mvfderiv I f p v) • σ p),
    letI : Z.IsContMDiff I ∞ := sm;
    letI : ∀ p : X, NormedAddCommGroup (Z.Fiber p) := fun _ => inferInstanceAs (NormedAddCommGroup F);
    letI : ∀ p : X, NormedSpace ℝ (Z.Fiber p) := fun _ => inferInstanceAs (NormedSpace ℝ F);
    let form := fun i (p : X) (v : TangentSpace I p) => Matrix.of (fun j k => a i j k p v);
    ∀ AZ : CovariantDerivative I F Z.Fiber,
      N.Fiber = Z.Fiber →
      HEq N.totalTopology Z.toTopologicalSpace →
      HEq N.fiberBundle Z.fiberBundle →
      HEq N.realVectorBundle Z.vectorBundle →
      (∀ p : X, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup F)) →
      (∀ p : X, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ F)) →
      (∀ p : X, HEq (N.realNormedFiber p) (inferInstance : NormedSpace ℝ F)) →
      HEq A AZ →
      (∀ p : X, HEq (N.determinant p) Δ) →
      (∀ v w : F, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) →
      (∀ i j p (v : F), Z.coordChange i j p v = Matrix.toEuclideanLin ((g j i p : SU2) : Matrix (Fin 2) (Fin 2) ℂ) v) →
      (∀ (i : Bool) (σ : (p : X) → Z.Fiber p) (p : X), p ∈ Z.baseSet i →
        MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun q : X => (⟨q,σ q⟩ : Z.TotalSpace)) p →
        ∀ v : TangentSpace I p,
          ((Z.localTriv i) (⟨p,AZ σ p v⟩ : Z.TotalSpace)).2 =
            (show F from mfderiv I 𝓘(ℝ,F)
                (fun q : X => ((Z.localTriv i) (⟨q,σ q⟩ : Z.TotalSpace)).2) p v) +
              Matrix.toEuclideanLin (form i p v) (((Z.localTriv i) (⟨p,σ p⟩ : Z.TotalSpace)).2)) →
      (∀ i, Z.baseSet i = S4StereographicMetric.sphereMap i '' domain i) →
      (∀ i, IsOpen (domain i)) →
      (∀ i k, ContDiffOn ℝ ∞ (C i k) (domain i)) →
      (∀ i p v, p ∈ Z.baseSet i →
        form i p v = ∑ k : Fin 4,
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coord i p) (mfderiv I 𝓘(ℝ,E) (coord i) p v)) k • matrixRead (C i k (coord i p))) →
      (∀ i x, x ∈ domain i → ∀ q : Fin 6,
        let Fcurv := fun j k => curvatureRow (fun l => C i l x)
          (fun j l => fderiv ℝ (C i l) x (b j)) j k;
        Fcurv (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q) +
          Fcurv (ASDGeometry.pairFirst (ASDGeometry.complementaryPair q))
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair q)) = 0) →
      let Sect := (p : X) → N.Fiber p;
      let Smooth := fun s : Sect => ContMDiff I (I.prod 𝓘(ℝ,F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s p));
      (∀ s t : Sect, Smooth s → Smooth t → ∀ (p : X) (v : TangentSpace I p),
        mvfderiv I (fun q => inner ℂ (s q) (t q)) p v =
          inner ℂ (A s p v) (t p) + inner ℂ (s p) (A t p v)) ∧
      (∀ s t : Sect, Smooth s → Smooth t → ∀ (p : X) (v : TangentSpace I p),
        mvfderiv I (fun q => N.determinant q ![s q,t q]) p v =
          N.determinant p ![A s p v,t p] + N.determinant p ![s p,A t p v]) ∧
      (∀ (a p : X) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet),
        S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt N A hA hC a p hp = 0)

open Filter
open KnotHolonomy.Analysis.SU2AngularConnection (su2 mem_su2)
attribute [local instance] LieRing.ofAssociativeRing

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Flat := S4StereographicMetric.E4
private abbrev Model := 𝓘(ℝ, Flat)
private abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Adjoint := OriginalUnitBallDilationPreservesItsActualFormFiberNorms.V

private abbrev coordinates (i : Bool) (p : Sphere) : Flat :=
  if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p

private theorem coordinates_sphereMap (i : Bool) (x : Flat) :
    coordinates i (S4StereographicMetric.sphereMap i x) = x := by
  cases i
  · change RoundS4CyclicGeometry.chartZeroOPH (S4StereographicMetric.sphereMap false x) = x
    rw [← S4StereographicTransitionPositive.actual_chart_transition.1]
    exact RoundS4CyclicGeometry.chartZero_inverse x
  · change RoundS4CyclicGeometry.chartInfinityOPH (S4StereographicMetric.sphereMap true x) = x
    rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_inverse x

private theorem coordinates_differentiable (i : Bool) (x : Flat) :
    MDifferentiableAt Model Model (coordinates i) (S4StereographicMetric.sphereMap i x) := by
  open RoundS4CyclicGeometry in
  cases i
  · change MDifferentiableAt Model Model (chartZeroOPH : Sphere → Flat)
      (S4StereographicMetric.sphereMap false x)
    rw [← S4StereographicTransitionPositive.actual_chart_transition.1, ← chartZeroOPH_inverse_literal]
    have hx : x ∈ chartZeroOPH.target := by rw [chartZero_target]; trivial
    exact (chartZeroOPH_smooth.contMDiffAt
      (chartZeroOPH.open_source.mem_nhds (chartZeroOPH.map_target hx))).mdifferentiableAt (by simp)
  · change MDifferentiableAt Model Model (chartInfinityOPH : Sphere → Flat)
      (S4StereographicMetric.sphereMap true x)
    rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1,
      ← chartInfinityOPH_inverse_literal]
    have hx : x ∈ chartInfinityOPH.target := by rw [chartInfinity_target]; trivial
    exact (chartInfinityOPH_smooth.contMDiffAt
      (chartInfinityOPH.open_source.mem_nhds (chartInfinityOPH.map_target hx))).mdifferentiableAt
        (by simp)

private theorem coordinates_nativeTangent (i : Bool) (x v : Flat) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (coordinates i (S4StereographicMetric.sphereMap i x))
      (mfderiv Model Model (coordinates i) (S4StereographicMetric.sphereMap i x)
        (S4StereographicMetric.nativeTangent i x v)) = v := by
  have hmap : MDifferentiableAt Model Model (S4StereographicMetric.sphereMap i) x :=
    (S4StereographicMetric.sphereMap_smooth i ∞).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp x (coordinates_differentiable i x) hmap
  have hfun : coordinates i ∘ S4StereographicMetric.sphereMap i = id :=
    funext (coordinates_sphereMap i)
  rw [hfun, mfderiv_id] at hchain
  have hvalue := (DFunLike.congr_fun hchain v).symm
  change (mfderiv Model Model (coordinates i) (S4StereographicMetric.sphereMap i x))
    ((mfderiv Model Model (S4StereographicMetric.sphereMap i) x) v) = v at hvalue
  exact hvalue

private theorem matrixRead_mem_su2 (T : Adjoint) : matrixRead T ∈ su2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let A := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model T
  have hMatrix : matrixRead T = LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap := by
    ext i j
    simp [ASDAdjoint.modelMatrix, LinearMap.toMatrix_apply, b, A]
  have hSkew : A.adjoint = -A := T.property.1
  have hTrace : LinearMap.trace ℂ ASDSectors.SU2Model A.toLinearMap = 0 := T.property.2
  rw [mem_su2, hMatrix]
  constructor
  · rw [← LinearMap.toMatrix_adjoint b b, ContinuousLinearMap.adjoint_toLinearMap, hSkew]
    simp
  · rw [← LinearMap.trace_eq_matrix_trace ℂ b.toBasis, hTrace]

private theorem matrixRead_sum_lie (u : Fin 4 → ℝ) (c : Fin 4 → Adjoint) :
    (∑ k, u k • matrixRead (c k)).conjTranspose + (∑ k, u k • matrixRead (c k)) = 0 ∧
      Matrix.trace (∑ k, u k • matrixRead (c k)) = 0 := by
  have hmem : (∑ k, u k • matrixRead (c k)) ∈ su2 :=
    su2.toSubmodule.sum_mem fun k _ =>
      su2.toSubmodule.smul_mem (u k) (matrixRead_mem_su2 (c k))
  obtain ⟨hskew, htrace⟩ := (mem_su2 _).mp hmem
  exact ⟨by rw [hskew, neg_add_cancel], htrace⟩

private def matrixReading : Adjoint →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap {
    toFun := matrixRead
    map_add' := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
    map_smul' := by
      intro r A
      ext i j
      rfl }

private theorem fderiv_matrixRead (c : Flat → Adjoint) (x v : Flat)
    (hc : DifferentiableAt ℝ c x) :
    fderiv ℝ (fun y => matrixRead (c y)) x v = matrixRead (fderiv ℝ c x v) :=
  DFunLike.congr_fun (matrixReading.hasFDerivAt.comp x hc.hasFDerivAt).fderiv v

private theorem matrixRead_curvature (C : Fin 4 → Adjoint) (J : Fin 4 → Fin 4 → Adjoint)
    (j k : Fin 4) :
    matrixRead (curvatureRow C J j k) =
      matrixRead (J j k) - matrixRead (J k j) +
        matrixRead (C j) * matrixRead (C k) - matrixRead (C k) * matrixRead (C j) := by
  obtain ⟨_, hSub, hAdd, hBracket, _⟩ := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  rw [curvatureRow, hAdd, hSub, hBracket, add_sub_assoc]

theorem the_same_chart_physical_fields_supply_the_native_rows :
    ExpectedSameChartPhysicalFieldsSupplyTheNativeRows := by
  dsimp only [ExpectedSameChartPhysicalFieldsSupplyTheNativeRows]
  intro domain C a hopen hsmooth hasd hform
  let form (i : Bool) (p : Sphere) (v : TangentSpace Model p) : Matrix2 :=
    Matrix.of (fun j k => a i j k p v)
  let pull (i : Bool) (j : Fin 4) (x : Flat) : Matrix2 :=
    form i (S4StereographicMetric.sphereMap i x)
      (S4StereographicMetric.nativeTangent i x (S4StereographicMetric.basis j))
  let flatCurv (i : Bool) (q : Fin 6) (x : Flat) : Matrix2 :=
    let j := ASDGeometry.pairFirst q
    let k := ASDGeometry.pairSecond q
    fderiv ℝ (pull i k) x (S4StereographicMetric.basis j) -
      fderiv ℝ (pull i j) x (S4StereographicMetric.basis k) +
      pull i j x * pull i k x - pull i k x * pull i j x
  let originalCurv (i : Bool) (x : Flat) (q : Fin 6) : Adjoint :=
    curvatureRow (fun l => C i l x) (fun j l => fderiv ℝ (C i l) x (S4StereographicMetric.basis j))
      (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q)
  have hLie (i : Bool) (p : Sphere) (v : TangentSpace Model p)
      (hp : p ∈ S4StereographicMetric.sphereMap i '' domain i) :
      (form i p v).conjTranspose + form i p v = 0 ∧ Matrix.trace (form i p v) = 0 := by
    unfold form
    rw [hform i p v hp]
    exact matrixRead_sum_lie _ _
  have hPull (i : Bool) (j : Fin 4) (x : Flat) (hx : x ∈ domain i) :
      pull i j x = matrixRead (C i j x) := by
    unfold pull form
    rw [hform i _ _ ⟨x, hx, rfl⟩]
    change (∑ k : Fin 4, (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (coordinates i (S4StereographicMetric.sphereMap i x))
        (mfderiv Model Model (coordinates i) (S4StereographicMetric.sphereMap i x)
          (S4StereographicMetric.nativeTangent i x (S4StereographicMetric.basis j)))) k •
            matrixRead (C i k (coordinates i (S4StereographicMetric.sphereMap i x)))) =
      matrixRead (C i j x)
    rw [coordinates_nativeTangent]
    simp only [coordinates_sphereMap, S4StereographicMetric.basis, PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · simp
  have hDeriv (i : Bool) (j : Fin 4) (x : Flat) (hx : x ∈ domain i) (v : Flat) :
      fderiv ℝ (pull i j) x v = matrixRead (fderiv ℝ (C i j) x v) := by
    have hlocal : pull i j =ᶠ[𝓝 x] fun y => matrixRead (C i j y) :=
      Filter.eventuallyEq_of_mem ((hopen i).mem_nhds hx) (fun y hy => hPull i j y hy)
    have hd : DifferentiableAt ℝ (C i j) x :=
      ((hsmooth i j).contDiffAt ((hopen i).mem_nhds hx)).differentiableAt (by simp)
    rw [hlocal.fderiv_eq]
    exact fderiv_matrixRead (C i j) x v hd
  have hCurv (i : Bool) (x : Flat) (q : Fin 6) (hx : x ∈ domain i) :
      flatCurv i q x = matrixRead (originalCurv i x q) := by
    unfold flatCurv originalCurv
    dsimp only
    rw [hDeriv i _ x hx, hDeriv i _ x hx, hPull i (ASDGeometry.pairFirst q) x hx,
      hPull i (ASDGeometry.pairSecond q) x hx, matrixRead_curvature]
  refine ⟨hLie, hPull, fun i x q hx => hCurv i x q hx, ?_⟩
  intro i x q hx
  change flatCurv i q x + flatCurv i (ASDGeometry.complementaryPair q) x = 0
  rw [hCurv i x q hx, hCurv i x (ASDGeometry.complementaryPair q) hx]
  change matrixReading (originalCurv i x q) +
    matrixReading (originalCurv i x (ASDGeometry.complementaryPair q)) = 0
  rw [← map_add, show originalCurv i x q +
    originalCurv i x (ASDGeometry.complementaryPair q) = 0 from hasd i x hx q, map_zero]

theorem the_same_removed_sphere_connection_preserves_hermitian_determinant_and_asd :
    ExpectedSameRemovedSphereConnectionPreservesHermitianDeterminantAndASD := by
  dsimp only [ExpectedSameRemovedSphereConnectionPreservesHermitianDeterminantAndASD]
  intro N Z sm g domain C a Δ A hA hC AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm
    hSameA hDet hDelta hTransition hLocal hBase hOpen hSmooth hForm hASD
  have hChart := the_same_chart_physical_fields_supply_the_native_rows domain C a hOpen hSmooth hASD
    (fun i p v hp => hForm i p v ((hBase i).symm ▸ hp))
  let h (i j : Bool) (p : Sphere) : Matrix2 := (g i j p : Matrix2)
  have hUnitary (i j : Bool) (p : Sphere) :
      p ∈ Z.baseSet i → p ∈ Z.baseSet j → h i j p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun _ _ => (g i j p).property
  have hPreservation :=
    S4SameNativeFundamentalConnectionPreservesSU2.same_native_fundamental_connection_preserves_hermitian_and_determinant
      Bool N Z sm h a Δ A AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm
      hSameA hTransition hLocal hDet hDelta hUnitary
      (fun i p hp v => hChart.1 i p v (hBase i ▸ hp))
  refine ⟨fun s t hs ht p v => (hPreservation s t hs ht p v).1,
    fun s t hs ht p v => (hPreservation s t hs ht p v).2, ?_⟩
  apply S4SameReconstructedRoundASD.same_reconstructed_connection_round_asd_of_original_flat_curvature
    Bool N Z sm h a A hA hC AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm
    hSameA hTransition hLocal
  intro i p hp
  obtain ⟨x, hx, hPoint⟩ := (hBase i ▸ hp : p ∈ S4StereographicMetric.sphereMap i '' domain i)
  exact ⟨i, x, hPoint, fun q => hChart.2.2.2 i x q hx⟩


end KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereConnectionKeepsItsSameMetricDeterminantAndASD
