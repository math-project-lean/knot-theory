import KnotHolonomy.ProofExecution20261113.OriginalTheNativeCurlOnOneParallelAxisHasItsActualChartEntries

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
open PhysicalTangentMetric.PhysicalTangent
open OriginalTheNativeCurlOnOneParallelAxisHasItsActualChartEntries

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalCurlUsesEveryPairOfTangentVectors

universe u

/-- For fixed second input both sides define linear maps of the first
input. Evaluating them on the spanning family and using skew symmetry
twice suffices. In particular the tangent module needs no norm. -/
private theorem alternating_extension
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : Fin 4 → V) (hB : ∀ u : V, ∃ a : Fin 4 → ℝ, (∑ i, a i • B i) = u)
    (Z : MultilinearMap ℝ (fun _ : Fin 2 => V) W)
    (J : V →ₗ[ℝ] Model 4) (F : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) (σ : W)
    (h : ∀ i k : Fin 4, Z ![B i,B k] - Z ![B k,B i] =
      (F (J (B i)) (J (B k)) - F (J (B k)) (J (B i))) • σ) :
    ∀ u v : V, Z ![u,v] - Z ![v,u] = (F (J u) (J v) - F (J v) (J u)) • σ := by
  classical
  let R (u v : V) : Prop :=
    Z ![u,v] - Z ![v,u] = (F (J u) (J v) - F (J v) (J u)) • σ
  have swap (u v : V) (huv : R u v) : R v u := by
    unfold R at huv ⊢
    rw [← neg_sub (Z ![u,v]), huv, ← neg_smul, neg_sub]
  have line (v : V) (hv : ∀ i, R (B i) v) (u : V) : R u v := by
    let A : V →ₗ[ℝ] W :=
      Z.toLinearMap (fun _ => v) 0 - Z.toLinearMap (fun _ => v) 1
    let C : V →ₗ[ℝ] W :=
      (((F.flip (J v)).toLinearMap.comp J) -
        ((F (J v)).toLinearMap.comp J)).smulRight σ
    have ha (x : V) : A x = Z ![x,v] - Z ![v,x] := by
      have h₀ : Function.update (fun _ : Fin 2 => v) 0 x = ![x,v] := by
        funext i
        fin_cases i <;> simp
      have h₁ : Function.update (fun _ : Fin 2 => v) 1 x = ![v,x] := by
        funext i
        fin_cases i <;> simp
      change Z (Function.update (fun _ => v) 0 x) -
        Z (Function.update (fun _ => v) 1 x) = _
      rw [h₀, h₁]
    have hc (x : V) : C x = (F (J x) (J v) - F (J v) (J x)) • σ := rfl
    have he (i : Fin 4) : A (B i) = C (B i) := by
      rw [ha, hc]
      exact hv i
    have hu : A u = C u := by
      obtain ⟨a, ha'⟩ := hB u
      rw [← ha', map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, map_smul, he]
    rw [ha, hc] at hu
    exact hu
  intro u v
  refine line v ?_ u
  intro i
  exact swap v (B i) (line (B i) (fun k => h k i) v)

/-- The inverse differential sends the standard orthonormal basis of
the model to the actual native fields evaluated at the chosen point. -/
private theorem frame_spans {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] (p : P) :
    let B := fun i : Fin 4 =>
      nativeChartCoordinateField (𝓡 4) p (EuclideanSpace.basisFun (Fin 4) ℝ i) p
    ∀ u : TangentSpace (𝓡 4) p, ∃ a : Fin 4 → ℝ, (∑ i, a i • B i) = u := by
  intro B u
  let c := extChartAt (𝓡 4) p
  let J : TangentSpace (𝓡 4) p →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c p
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hi : J.IsInvertible := isInvertible_mfderiv_extChartAt (I := 𝓡 4) hp
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hB (i : Fin 4) : J.inverse (b i) = B i := rfl
  have hrepr := congrArg (fun w => J.inverse w) (b.sum_repr (J u))
  simp only [map_sum, map_smul, hB] at hrepr
  exact ⟨fun i => b.repr (J u) i, hrepr.trans (hi.inverse_apply_eq.mpr rfl)⟩

/-- The native antisymmetric jet has the scalar chart curl as its
coefficient on the given axis for every pair of physical tangent vectors. -/
theorem the_same_physical_curl_uses_every_pair_of_tangent_vectors :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let D := S.nativeAdjoint;
  let Tan := TangentSpace (𝓡 4) (M := P);
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (T : ASDAdjoint.CovariantTensor E 1)
    (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j → SmoothTensor ad T →
    (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
    ∀ p : P, (∀ u : Tan p, D.val (fun q => j q 0) p u = 0) →
    let c := extChartAt (𝓡 4) p;
    let z := c p;
    let J : Tan p →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c p;
    let L : ∀ w : Model 4, Model 4 →L[ℝ] Tan (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let Y := fun w : Model 4 => (α (c.symm w)).comp (L w);
    let Z := CovariantSobolev.jetAt ad g D.val T 1 p;
    ContDiffOn ℝ ∞ Y c.target →
    ∀ u v : Tan p, Z ![u,v] - Z ![v,u] =
      (fderiv ℝ Y z (J u) (J v) - fderiv ℝ Y z (J v) (J u)) • j p 0
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E g ad D Tan j T α hj hT haxis p hpar c z J L Y Z hY
  let B := fun i : Fin 4 =>
    nativeChartCoordinateField (𝓡 4) p (EuclideanSpace.basisFun (Fin 4) ℝ i) p
  let H := AdjointFirstCovariantTensor.firstTensor E S.adjoint g D.val T hT p
  have hval (u v : Tan p) : H ![u,v] = Z ![u,v] :=
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E S.adjoint g D.val T hT p)
      ![u,v]
  have chart := the_native_curl_on_one_parallel_axis_has_its_actual_chart_entries
    S j T α hj hT haxis p hpar hY
  have hB (i k : Fin 4) :
      H ![B i,B k] - H ![B k,B i] =
        (fderiv ℝ Y z (J (B i)) (J (B k)) - fderiv ℝ Y z (J (B k)) (J (B i))) • j p 0 := by
    rw [hval, hval]
    exact chart i k
  intro u v
  rw [← hval u v, ← hval v u]
  exact alternating_extension B (frame_spans p) H.toMultilinearMap J.toLinearMap
    (fderiv ℝ Y z) (j p 0) hB u v

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let D := S.nativeAdjoint;
  let Tan := TangentSpace (𝓡 4) (M := P);
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (T : ASDAdjoint.CovariantTensor E 1)
    (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j → SmoothTensor ad T →
    (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
    ∀ p : P, (∀ u : Tan p, D.val (fun q => j q 0) p u = 0) →
    let c := extChartAt (𝓡 4) p;
    let z := c p;
    let J : Tan p →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c p;
    let L : ∀ w : Model 4, Model 4 →L[ℝ] Tan (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let Y := fun w : Model 4 => (α (c.symm w)).comp (L w);
    let Z := CovariantSobolev.jetAt ad g D.val T 1 p;
    ContDiffOn ℝ ∞ Y c.target →
    ∀ u v : Tan p, Z ![u,v] - Z ![v,u] =
      (fderiv ℝ Y z (J u) (J v) - fderiv ℝ Y z (J v) (J u)) • j p 0 := the_same_physical_curl_uses_every_pair_of_tangent_vectors.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalCurlUsesEveryPairOfTangentVectors
