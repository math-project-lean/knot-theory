import KnotHolonomy.ProofExecution20261113.OriginalOneFixedSmoothSamplePaysExactlyTheMovingProjectionError
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows

open Filter MeasureTheory
open scoped _root_.Topology ENNReal
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheFourEndRowsMeasureExactlyTheSameZeroSlotDifference
open OriginalTheSameRoughEndRowsAreMeasurableAndContractTheZeroSlot

open OriginalOneFixedSmoothSamplePaysExactlyTheMovingProjectionError

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualCylinderDirectionsHaveTheOneStaticBoundaryReadingAndSampleError

universe u

private theorem spatial_reading
    (K : Representative)
    (C : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K)
    (ν : ℝ) (hν : 0 < ν) (j : Fin 3) :
    let Y := KnotHolonomy.Family.KnotComplement.Complement K
    let v := fun y : Y => patchedConeFrame K ν 1 y j
    let h := fun y : Y => SU2HilbertTrace.toActual.symm
      (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 y (v y))
    Continuous h ∧ ∀ y, SU2HilbertTrace.toMatrix (h y) = C.val y (v y) := by
  let _ : LieRing Matrix2 := LieRing.ofAssociativeRing
  let _ : Module ℝ su2 := GaugeGeometry.nativeSU2Module
  let Y := KnotHolonomy.Family.KnotComplement.Complement K
  let v := fun y : Y => patchedConeFrame K ν 1 y j
  have hev := GaugeGeometry.tangentFormToSU2_evaluation_contMDiff
    (𝓡 3) C.val C.property.1 C.property.2
  have hsec : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y : Y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) :=
    patchedConeFrame_contMDiff K hν.ne' 1 j
  have hh := SU2HilbertTrace.toActual.symm.contDiff.comp_contMDiff hev
  refine ⟨(hh.comp hsec).continuous, ?_⟩
  intro y
  exact (SU2HilbertTrace.toMatrix_symm
    (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 y (v y))).trans
      (GaugeGeometry.tangentFormToSU2_coe (𝓡 3) C.val C.property.1 y (v y))

private theorem static_rows
    (K : Representative)
    (C : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K)
    (ν : ℝ) (hν : 0 < ν) :
    let Y := KnotHolonomy.Family.KnotComplement.Complement K
    let v := fun y : Y => patchedConeFrame K ν 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
    (∀ i, Continuous (b₀ i) ∧ ∀ t s y, b₀ i (t, y) = b₀ i (s, y)) ∧
    (∀ p, b₀ 0 p = 0) ∧
    (∀ (j : Fin 3) t y, SU2HilbertTrace.toMatrix (b₀ j.succ (t, y)) = C.val y (v y j)) := by
  let Y := KnotHolonomy.Family.KnotComplement.Complement K
  let v := fun y : Y => patchedConeFrame K ν 1 y
  let h := fun (j : Fin 3) (y : Y) => SU2HilbertTrace.toActual.symm
    (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 y (v y j))
  let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
    Fin.cons (fun _ => 0) (fun j p => h j p.2)
  have hz : b₀ 0 = fun _ => 0 := rfl
  have hs (j : Fin 3) : b₀ j.succ = fun p => h j p.2 := by
    simp only [b₀, Fin.cons_succ]
  refine ⟨?_, fun p => congrFun hz p, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨continuous_const, fun _ _ _ => rfl⟩
    · change Continuous (b₀ j.succ) ∧
        ∀ t s y, b₀ j.succ (t, y) = b₀ j.succ (s, y)
      rw [hs]
      exact ⟨(spatial_reading K C ν hν j).1.comp continuous_snd, fun _ _ _ => rfl⟩
  · intro j t y
    change SU2HilbertTrace.toMatrix (b₀ j.succ (t, y)) = C.val y (v y j)
    rw [hs]
    exact (spatial_reading K C ν hν j).2 y

private theorem projection_sum
    (A : Model 3 →L[ℝ] Matrix2)
    (V : Fin 4 → Model 3 × ℝ)
    (d : Fin 4 → Matrix2)
    (hzero : (V 0).1 = 0) (hd : d 0 = 0)
    (hsp : ∀ j : Fin 3, d j.succ = A (V j.succ).1)
    (m : Fin 4 → ℝ) :
    A (∑ k, m k • V k).1 = ∑ k, m k • d k := by
  let L := A.comp (ContinuousLinearMap.fst ℝ (Model 3) ℝ)
  change L (∑ k, m k • V k) = ∑ k, m k • d k
  rw [map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ (fun k : Fin 4 => m k • d k)]
  have hL (k : Fin 4) : L (m k • V k) = m k • A (V k).1 := map_smul L _ _
  congr 1
  · rw [hL, hzero, map_zero, hd]
  · exact Finset.sum_congr rfl fun j _ => (hL j.succ).trans
      (congrArg (fun D : Matrix2 => m j.succ • D) (hsp j).symm)

theorem both_actual_cylinder_directions_have_the_one_static_boundary_reading_and_sample_error :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    letI : MeasurableSpace P := borel P
    let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)
    let C := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
    let B' := fun i p => η (b₀ i p)
    (∀ i, Continuous (b₀ i) ∧ ∀ t s y, b₀ i (t, y) = b₀ i (s, y)) ∧
    (∀ p, B' 0 p = 0) ∧
    (∀ (j : Fin 3) t y, SU2HilbertTrace.toMatrix (b₀ j.succ (t, y)) = C.val y (v y j)) ∧
    (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)),
      let y := ASDGeometry.endBoundaryPoint G e p hp
      let V := Pro002Resume.OriginalEndJointNativeDirections.actualBoundaryCylinderDirection
        (K := K) e (ν : ℝ) 1 (y, p.2)
      ∀ m : Fin 4 → ℝ,
        C.val y (ASDGeometry.endSpatialVector G e p hp (∑ k, m k • V k)) =
          ∑ k, m k • SU2HilbertTrace.toMatrix (b₀ k (p.2.val, y))) ∧
    (∀ y i,
      let B := fun _ : EuclideanSpace ℝ (Fin 4) => B' i (0, y)
      (∀ z, fderiv ℝ B z = 0) ∧ ∀ t : ℝ, B' i (t, y) = B (t • EuclideanSpace.single 0 1)) ∧
    ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      ActualUncutEndRead S e c →
    ∀ a b : ℝ, 1 < a →
    let m := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
    ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
      ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
    ∀ (y : S.Configuration) (U : ASDAdjoint.CovariantTensor E 1),
      ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    ∀ g : Lp (Quaternion ℝ) 2 m, (∀ᵐ p ∂m, ‖g p‖ = 1) →
    ∀ (f : Lp F 2 m) (R : ℝ × Y → F),
      (∀ᵐ p ∂m, ∀ i, R p i = f p i - g p * ((B' i p + X U p i) - (B' i p + X T p i))) →
    ∃ H₀ : Lp F 2 m,
      (∀ᵐ p ∂m, ∀ i, H₀ p i = g p * ((B' i p + X U p i) - (B' i p + X T p i))) ∧
      ‖H₀‖ ≤ dist y x ∧ (⇑(f - H₀) =ᵐ[m] R) ∧ MemLp R 2 m := by
  intro K disk ν omega S hGeom hν e ψ hψ
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement G
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let η := ψ.comp SU2HilbertTrace.toMatrix
  let Y := EndBase K e
  let r (t : ℝ) : Completion.PositiveTime :=
    ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
  let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
    actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
  let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
      PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
    WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
  letI : MeasurableSpace P := borel P
  let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis (T q)
  let C := S.boundary e
  let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
  let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
    Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
      (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
  let B' := fun i p => η (b₀ i p)
  obtain ⟨hcont, hz, hsp⟩ := static_rows (ASDGeometry.endKnot (K := K) e) C (ν : ℝ) hν
  refine ⟨hcont, ?_, hsp, ?_, ?_, ?_⟩
  · intro p
    change η (b₀ 0 p) = 0
    have he : b₀ 0 p = 0 := hz p
    rw [he, map_zero]
  · intro p hp
    let y := ASDGeometry.endBoundaryPoint G e p hp
    let V := Pro002Resume.OriginalEndJointNativeDirections.actualBoundaryCylinderDirection
      (K := K) e (ν : ℝ) 1 (y, p.2)
    let d := fun k => SU2HilbertTrace.toMatrix (b₀ k (p.2.val, y))
    have hd : d 0 = 0 := by
      change SU2HilbertTrace.toMatrix (b₀ 0 (p.2.val, y)) = 0
      have he : b₀ 0 (p.2.val, y) = 0 := hz _
      rw [he, map_zero]
    have hV (j : Fin 3) : (V j.succ).1 = v y j := by
      simp only [V, Pro002Resume.OriginalEndJointNativeDirections.actualBoundaryCylinderDirection,
        Fin.cons_succ, v]
    have hs (j : Fin 3) : d j.succ = C.val y (V j.succ).1 := by
      rw [hV]
      exact hsp j p.2.val y
    refine fun m => ?_
    change C.val y (ASDGeometry.endSpatialVector G e p hp (∑ k, m k • V k)) =
      ∑ k, m k • d k
    rw [OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_end_spatial_tangent_is_the_actual_product_projection
      G e p hp (∑ k, m k • V k)]
    exact projection_sum (C.val y) V d rfl hd hs m
  · intro y i
    refine ⟨?_, ?_⟩
    · intro z
      change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 4) => B' i (0, y)) z = 0
      rw [fderiv_const_apply]
    · intro t
      exact congrArg (fun w => η w) ((hcont i).2 t 0 y)
  · refine fun c hc a b ha => ?_
    let m := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
    refine fun x T hx y U hy g hg f R hR => ?_
    change (fun q => x.val 0 q) =ᵐ[S.measure] Z T at hx
    change (fun q => y.val 0 q) =ᵐ[S.measure] Z U at hy
    have hcancel (p : ℝ × Y) (i : Fin 4) :
        (B' i p + X U p i) - (B' i p + X T p i) = X U p i - X T p i :=
      add_sub_add_left_eq_sub _ _ _
    have hplain : ∀ᵐ p ∂m, ∀ i, R p i = f p i - g p * (X U p i - X T p i) := by
      filter_upwards [hR] with p hp
      intro i
      rw [← hcancel p i]
      exact hp i
    obtain ⟨H₀, hread, hdist, hres, hmem⟩ :=
      one_fixed_smooth_sample_pays_exactly_the_moving_projection_error
        S hGeom hν e ψ hψ c hc a b ha x T hx y U hy g hg f R hplain
    refine ⟨H₀, ?_, hdist, hres, hmem⟩
    filter_upwards [hread] with p hp
    intro i
    change H₀ p i = g p * ((B' i p + X U p i) - (B' i p + X T p i))
    rw [hcancel p i]
    exact hp i

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    letI : MeasurableSpace P := borel P
    let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)
    let C := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
    let B' := fun i p => η (b₀ i p)
    (∀ i, Continuous (b₀ i) ∧ ∀ t s y, b₀ i (t, y) = b₀ i (s, y)) ∧
    (∀ p, B' 0 p = 0) ∧
    (∀ (j : Fin 3) t y, SU2HilbertTrace.toMatrix (b₀ j.succ (t, y)) = C.val y (v y j)) ∧
    (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)),
      let y := ASDGeometry.endBoundaryPoint G e p hp
      let V := Pro002Resume.OriginalEndJointNativeDirections.actualBoundaryCylinderDirection
        (K := K) e (ν : ℝ) 1 (y, p.2)
      ∀ m : Fin 4 → ℝ,
        C.val y (ASDGeometry.endSpatialVector G e p hp (∑ k, m k • V k)) =
          ∑ k, m k • SU2HilbertTrace.toMatrix (b₀ k (p.2.val, y))) ∧
    (∀ y i,
      let B := fun _ : EuclideanSpace ℝ (Fin 4) => B' i (0, y)
      (∀ z, fderiv ℝ B z = 0) ∧ ∀ t : ℝ, B' i (t, y) = B (t • EuclideanSpace.single 0 1)) ∧
    ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      ActualUncutEndRead S e c →
    ∀ a b : ℝ, 1 < a →
    let m := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
    ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
      ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
    ∀ (y : S.Configuration) (U : ASDAdjoint.CovariantTensor E 1),
      ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    ∀ g : Lp (Quaternion ℝ) 2 m, (∀ᵐ p ∂m, ‖g p‖ = 1) →
    ∀ (f : Lp F 2 m) (R : ℝ × Y → F),
      (∀ᵐ p ∂m, ∀ i, R p i = f p i - g p * ((B' i p + X U p i) - (B' i p + X T p i))) →
    ∃ H₀ : Lp F 2 m,
      (∀ᵐ p ∂m, ∀ i, H₀ p i = g p * ((B' i p + X U p i) - (B' i p + X T p i))) ∧
      ‖H₀‖ ≤ dist y x ∧ (⇑(f - H₀) =ᵐ[m] R) ∧ MemLp R 2 m := both_actual_cylinder_directions_have_the_one_static_boundary_reading_and_sample_error.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothActualCylinderDirectionsHaveTheOneStaticBoundaryReadingAndSampleError
