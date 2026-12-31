import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection

universe u

open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotComplement
open scoped Matrix.Norms.Elementwise

set_option linter.style.haveILetI false

private def recordBoundary (stage : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn s!"B1038_BOUNDARY {stage} {← IO.monoMsNow}"
  stderr.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem boundaryInclusion_invertible (B : Representative)
    (p : KnotHolonomy.Family.KnotComplement.Complement B) :
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement B → UnitS3) p).IsInvertible := by
  classical
  let U := complementOpen B
  let inc : U → UnitS3 := Subtype.val
  let q : U := p
  let lift : UnitS3 → U := fun y => if hy : y ∈ U then ⟨y,hy⟩ else q
  have hNear : inc ∘ lift =ᶠ[𝓝 q.val] id := by
    filter_upwards [U.isOpen.mem_nhds q.property] with y hy
    change inc (if hy' : y ∈ U then ⟨y,hy'⟩ else q) = y
    have hyU : y ∈ U := hy
    rw [dite_eq_left hyU]
  have hL : ContMDiffAt (𝓡 3) (𝓡 3) ∞ lift q.val :=
    (ContMDiffAt.subtypeVal_comp_iff U lift q.val).mp
      (contMDiffAt_id.congr_of_eventuallyEq hNear)
  have hInc : MDifferentiableAt (𝓡 3) (𝓡 3) inc q :=
    ((contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffAt (x := q) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ inc q).mdifferentiableAt (by simp)
  have hLeft : lift ∘ inc = id := by
    funext y
    change (if hy : y.val ∈ U then ⟨y.val,hy⟩ else q) = y
    have hy : y.val ∈ U := y.property
    rw [dite_eq_left hy]
  have hComp := mfderiv_comp q (hL.mdifferentiableAt (by simp)) hInc
  rw [hLeft, mfderiv_id] at hComp
  have hInjective : Function.Injective (mfderiv (𝓡 3) (𝓡 3) inc q) := by
    intro v w heq
    have hv := congrArg (fun L => L v) hComp
    have hw := congrArg (fun L => L w) hComp
    change v = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q v) at hv
    change w = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q w) at hw
    exact hv.trans ((congrArg (fun t : Model 3 => mfderiv (𝓡 3) (𝓡 3) lift q.val t) heq).trans hw.symm)
  exact ⟨(LinearMap.linearEquivOfInjective (mfderiv (𝓡 3) (𝓡 3) inc q).toLinearMap
    hInjective rfl).toContinuousLinearEquiv, rfl⟩

private def cylinderSlice (K : Representative) (tm : Completion.PositiveTime)
    (y : Complement K) : UnitS3 × Completion.PositiveTime :=
  (y.val, tm)

private theorem cylinderSlice_smooth (K : Representative) (tm : Completion.PositiveTime) :
    ContMDiff (𝓡 3) Completion.ambientEndModel ∞ (cylinderSlice K tm) :=
  (contMDiff_subtype_val (I := 𝓡 3) (U := complementOpen K)).prodMk contMDiff_const

private theorem boundary_spatial_slice_derivative
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (e : Bool) (tm : Completion.PositiveTime)
    (y : Complement (ASDGeometry.endKnot (K := K) e))
    (hp : ASDGeometry.openEndMap (d := disk) e (cylinderSlice _ tm y) ∉
        range (Completion.surfaceMap disk))
    (w : TangentSpace Completion.ambientEndModel (cylinderSlice _ tm y)) (hw : w.2 = 0) :
    mfderiv (𝓡 3) Completion.ambientEndModel (cylinderSlice _ tm) y
      (ASDGeometry.endSpatialVector G e (cylinderSlice _ tm y) hp w) = w := by
  let inc : Complement (ASDGeometry.endKnot (K := K) e) → UnitS3 := Subtype.val
  have hiSmooth : ContMDiff (𝓡 3) (𝓡 3) ∞ inc :=
    contMDiff_subtype_val (I := 𝓡 3) (U := complementOpen _)
  have hi := (hiSmooth y).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) (fun _ : Complement (ASDGeometry.endKnot (K := K) e) => tm) y :=
    mdifferentiableAt_const
  let Z := ASDGeometry.endSpatialVector G e (cylinderSlice _ tm y) hp w
  have hInv : mfderiv (𝓡 3) (𝓡 3) inc y Z = w.1 := by
    change mfderiv (𝓡 3) (𝓡 3) inc y
      ((mfderiv (𝓡 3) (𝓡 3) inc y).inverse w.1) = w.1
    exact ((boundaryInclusion_invertible _ y).inverse_apply_eq
      (x := (mfderiv (𝓡 3) (𝓡 3) inc y).inverse w.1) (y := w.1) |>.mp rfl).symm
  change mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ,ℝ)) (fun b => (inc b,tm)) y Z = _
  rw [mfderiv_prodMk hi ht, mfderiv_const]
  exact Prod.ext hInv hw.symm

run_cmd recordBoundary "SPATIAL_SLICE_DIFFERENTIAL_CHECKED"

private abbrev RealEnd := SU2Model →L[ℝ] SU2Model

private def endColorProjection : RealEnd →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  AdjointModelIdentification.modelIdentification.val.toLinearIsometry.toContinuousLinearMap.comp
    originalModelAdjointCoefficientRetraction

private def endMatrix : RealEnd →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun D i j => D (EuclideanSpace.basisFun (Fin 2) ℂ j) i
    map_add' := by
      intro D E
      ext i j
      rfl
    map_smul' := by
      intro a D
      ext i j
      rfl }

private theorem endMatrix_realEndInclusion (X : ASDAdjoint.AdjointModel) :
    endMatrix (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model X) =
      SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val X) :=
  (AdjointModelIdentification.modelIdentification_full_value X).symm

private def matrixAction (A : Matrix2) (x : SU2Model) : SU2Model :=
  WithLp.toLp 2 (A *ᵥ fun j => x j)

private theorem matrixAction_basis (A : Matrix2) (j : Fin 2) (i : Fin 2) :
    matrixAction A (EuclideanSpace.basisFun (Fin 2) ℂ j) i = A i j := by
  have hBasis : (fun k => EuclideanSpace.basisFun (Fin 2) ℂ j k) = Pi.single j 1 := by
    funext k
    rw [EuclideanSpace.basisFun_apply]
    rfl
  change (A *ᵥ fun k => EuclideanSpace.basisFun (Fin 2) ℂ j k) i = _
  rw [hBasis, Matrix.mulVec_single_one]
  rfl

private theorem complex_end_action_from_columns (L : SU2Model →L[ℂ] SU2Model)
    (x : SU2Model) (i : Fin 2) :
    L x i = ∑ j, endMatrix (L.restrictScalars ℝ) i j * x j := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hs : (∑ j, x j • b j) = x := b.sum_repr x
  calc
    _ = L (∑ j, x j • b j) i := congrArg (fun v => L v i) hs.symm
    _ = _ := by
      rw [map_sum]
      let eval : SU2Model →L[ℂ] ℂ := PiLp.proj (p := 2) (β := fun _ : Fin 2 => ℂ) i
      change eval (∑ j, L (x j • b j)) = _
      rw [map_sum]
      simp only [map_smul]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private theorem endMatrix_connection_formula (R D : RealEnd) (W : SU2Model →L[ℂ] SU2Model)
    (A : Matrix2) (h : ∀ x, R x = D x + matrixAction A (W x) - W (matrixAction A x)) :
    endMatrix R = endMatrix D +
      (A * endMatrix (W.restrictScalars ℝ) - endMatrix (W.restrictScalars ℝ) * A) := by
  ext i j
  let b := EuclideanSpace.basisFun (Fin 2) ℂ j
  have h₀ := congrArg (fun x : SU2Model => x i) (h b)
  change endMatrix R i j = (D b + matrixAction A (W b) - W (matrixAction A b)) i at h₀
  rw [PiLp.sub_apply, PiLp.add_apply] at h₀
  have hleft : matrixAction A (W b) i = (A * endMatrix (W.restrictScalars ℝ)) i j := rfl
  have hright : W (matrixAction A b) i = (endMatrix (W.restrictScalars ℝ) * A) i j := by
    rw [complex_end_action_from_columns]
    change (∑ k, endMatrix (W.restrictScalars ℝ) i k * matrixAction A b k) =
      ∑ k, endMatrix (W.restrictScalars ℝ) i k * A k j
    simp only [b, matrixAction_basis]
  rw [h₀, hleft, hright]
  change D b i + (A * endMatrix (W.restrictScalars ℝ)) i j -
      (endMatrix (W.restrictScalars ℝ) * A) i j =
    D b i + ((A * endMatrix (W.restrictScalars ℝ)) i j -
      (endMatrix (W.restrictScalars ℝ) * A) i j)
  abel

private theorem hilbert_matrix_injective : Function.Injective SU2HilbertTrace.toMatrix := by
  intro X Y h
  apply SU2HilbertTrace.toActual.injective
  apply Subtype.val_injective
  exact h

run_cmd recordBoundary "ACTUAL_MATRIX_COMMUTATOR_CHECKED"
run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
theorem same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative :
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
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  S.GeometryConditions →
  ∀ (e : Bool) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let boundaryD := hilbertNativeAdjointConnection (𝓡 3) A hA;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      ∃ (hp : ∀ y : B, off e (y.val,tm))
        (sl : ConeSmoothSection Kb C),
        let z := fun y : B => (y.val,tm);
        let q := fun y : B => ASDGeometry.endPoint G e (z y) (hp y);
        let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
          (idColor (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e p x) : C);
        (∀ y : B, sl y = read (q y) (T (q y) 0)) ∧
        ∀ (y : B) (w : TangentSpace Completion.ambientEndModel (z y)), w.2 = 0 →
          let v := ASDGeometry.endVector G e (z y) (hp y) w;
          let Z := ASDGeometry.endSpatialVector G e (z y) (hp y) w;
          read (q y) (CovariantSobolev.jetAt ad g Dref.val T 1 (q y) ![v]) =
            boundaryD (fun b : B => sl b) y Z
:= by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  intro E J g Aref Dref ad cyl off C idColor hGeom e tm ht Kb B A hA boundaryD T hT
  let z₀ : B → cyl := cylinderSlice Kb tm
  have hp : ∀ y : B, off e (z₀ y) := by
    intro y
    cases e
    · change (y.val,tm) ∉ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
      rw [G.innerOpenEnd_surface_preimage]
      exact y.property
    · change (y.val,tm) ∉ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
      rw [G.outerOpenEnd_surface_preimage]
      exact y.property
  let σ : ASDAdjoint.Section E := fun p => T p 0
  have hσ : ASDAdjoint.SmoothSection E J σ := original_smooth_scalar_tensor_section E J T hT
  let W : cyl → RealEnd := originalActualAdjointEndSection E e σ
  have hz : ContMDiff (𝓡 3) Completion.ambientEndModel ∞ z₀ := cylinderSlice_smooth Kb tm
  have hW (y : B) : ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,RealEnd) ∞ W (z₀ y) :=
    original_actual_adjoint_endSection_smooth E J e σ hσ (z₀ y) (hp y)
  have hSlice : ContMDiff (𝓡 3) 𝓘(ℝ,RealEnd) ∞ (W ∘ z₀) := fun y =>
    (hW y).comp y (hz y)
  let c : B → C := fun y => endColorProjection (W (z₀ y))
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ,C) ∞ c := endColorProjection.contDiff.contMDiff.comp hSlice
  let sl : ConeSmoothSection Kb C :=
    ⟨c, (contMDiff_trivial_section_iff (𝓡 3) C c).mpr hc⟩
  refine ⟨hp,sl,?_⟩
  intro z q read
  have hRecover (y : B) :
      ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
        (originalActualAdjointEndCoefficient E e (q y) (σ (q y))) = W (z₀ y) :=
    original_actual_end_adjoint_coefficient_recovers_endSection E e σ (z₀ y) (hp y)
  have hRead (y : B) : sl y = read (q y) (T (q y) 0) := by
    change endColorProjection (W (z₀ y)) = _
    rw [← hRecover y]
    change idColor (originalModelAdjointCoefficientRetraction
      (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
        (originalActualAdjointEndCoefficient E e (q y) (σ (q y))))) = _
    rw [original_model_adjoint_coefficient_retraction_full_value]
  have hSlMatrix (y : B) : SU2HilbertTrace.toMatrix (sl y) = endMatrix (W (z₀ y)) := by
    rw [hRead y, ← hRecover y]
    exact (endMatrix_realEndInclusion _).symm
  refine ⟨hRead,?_⟩
  intro y w hw v Z
  have hVelocity : mfderiv (𝓡 3) Completion.ambientEndModel z₀ y Z = w :=
    boundary_spatial_slice_derivative G e tm y (hp y) w hw
  let D := mvfderiv Completion.ambientEndModel W (z₀ y) w
  have hDiff : mvfderiv (𝓡 3) (W ∘ z₀) y Z = D := by
    have h := mvfderiv_comp_apply y ((hW y).mdifferentiableAt (by simp))
      ((hz y).mdifferentiableAt (by simp)) Z
    rw [hVelocity] at h
    exact h
  have hColorDiff : SU2HilbertTrace.toMatrix (mvfderiv (𝓡 3) (fun b : B => sl b) y Z) =
      endMatrix D := by
    have heq : (fun b : B => SU2HilbertTrace.toMatrix (sl b)) = fun b => endMatrix (W (z₀ b)) :=
      funext hSlMatrix
    have hLeft := DFunLike.congr_fun
      (clm_mvfderiv_comp (𝓡 3) SU2HilbertTrace.toMatrix ((hc y).mdifferentiableAt (by simp))) Z
    change mvfderiv (𝓡 3) (fun b : B => SU2HilbertTrace.toMatrix (sl b)) y Z =
      SU2HilbertTrace.toMatrix (mvfderiv (𝓡 3) (fun b : B => sl b) y Z) at hLeft
    have hRight := DFunLike.congr_fun
      (clm_mvfderiv_comp (𝓡 3) endMatrix ((hSlice y).mdifferentiableAt (by simp))) Z
    change mvfderiv (𝓡 3) (fun b : B => endMatrix (W (z₀ b))) y Z =
      endMatrix (mvfderiv (𝓡 3) (W ∘ z₀) y Z) at hRight
    rw [heq] at hLeft
    exact hLeft.symm.trans (hRight.trans (congrArg endMatrix hDiff))
  let a := Dref.val σ (q y) v
  let R := (originalActualEndomorphismCoefficient E e (q y) a).restrictScalars ℝ
  let Wc := originalActualEndomorphismCoefficient E e (q y) (σ (q y))
  have hWc : W (z₀ y) = Wc.restrictScalars ℝ := by
    unfold W originalActualAdjointEndSection
    have hoff : ASDGeometry.openEndMap (d := disk) e (z₀ y) ∉ range (Completion.surfaceMap disk) := hp y
    rw [dite_eq_left hoff]
    rfl
  have hRMatrix : endMatrix R = SU2HilbertTrace.toMatrix (read (q y) a) := by
    obtain ⟨V,hV⟩ := original_actual_end_adjoint_framing_from_existing_unitary_conjugation E e (z₀ y) (hp y)
    have hL : ASDAdjoint.AdjointFiber.realEndInclusion SU2Model (V a) = R := by
      change (ASDAdjoint.AdjointFiber.toEnd SU2Model (V a)).restrictScalars ℝ = R
      rw [hV]
      rfl
    have hReadA : idColor (V a) = read (q y) a := by
      change idColor (V a) = idColor (originalModelAdjointCoefficientRetraction R)
      rw [← hL, original_model_adjoint_coefficient_retraction_full_value]
    rw [← hL, endMatrix_realEndInclusion, hReadA]
  have hBoundary : ASDGeometry.endBoundaryPoint G e (z₀ y) (hp y) = y := Subtype.ext rfl
  have hAction (x : SU2Model) :
      originalActualBoundaryEndAction G S.boundary e (z₀ y) (hp y) w x = matrixAction (A y Z) x := by
    unfold originalActualBoundaryEndAction
    change WithLp.toLp 2 (fun i => ∑ j : Fin 2,
      A (ASDGeometry.endBoundaryPoint G e (z₀ y) (hp y)) Z i j * x j) = _
    rw [hBoundary]
    rfl
  have hNative (x : SU2Model) :
      R x = D x + matrixAction (A y Z) (Wc x) - Wc (matrixAction (A y Z) x) := by
    have h := original_actual_native_adjoint_end_coefficient_formula E J S.boundary
      S.reference hGeom.ends Dref e σ hσ (z₀ y) ht (hp y) w x
    change R x = D x + originalActualBoundaryEndAction G S.boundary e (z₀ y) (hp y) w (W (z₀ y) x) -
      W (z₀ y) (originalActualBoundaryEndAction G S.boundary e (z₀ y) (hp y) w x) at h
    simpa only [hAction,hWc,ContinuousLinearMap.coe_restrictScalars'] using h
  have hBalance := endMatrix_connection_formula R D Wc (A y Z) hNative
  have hFirst : CovariantSobolev.jetAt ad g Dref.val T 1 (q y) ![v] = a :=
    actual_scalar_first_jet_is_native_derivative E J g Aref Dref T (q y) ![v]
  rw [hFirst]
  apply hilbert_matrix_injective
  change SU2HilbertTrace.toMatrix (read (q y) a) =
    SU2HilbertTrace.toMatrix (hilbertNativeAdjointConnection (𝓡 3) A hA (fun b : B => sl b) y Z)
  rw [hilbertNativeAdjointConnection_apply, map_add, SU2HilbertTrace.toMatrix_adjoint,
    tangentFormToSU2_coe, hColorDiff, ← hRMatrix, hBalance, ← hWc, ← hSlMatrix]
run_cmd recordBoundary "EXACT_ORIGINAL_SPATIAL_JET_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection
