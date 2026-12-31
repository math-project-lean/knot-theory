import KnotHolonomy.ProofExecution20261113.S4TwistedPatchedIsometrySmooth
import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
import KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open scoped Topology
open Set Bundle Manifold Module Function Filter
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4TwistedFiniteCoordinateProjector

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B233:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_65b696f453b3_B233_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B233" then
    IO.FS.withFile "B233_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev PatchIndex (r : ℕ) := Fin r × (Fin 2 × Fin 2)
private abbrev ProductModel (r : ℕ) := EuclideanSpace ℂ (PatchIndex r)
private abbrev CoordinateModel (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev CoordinateOperator (n : ℕ) := CoordinateModel n →L[ℂ] CoordinateModel n

private def coordinateReindex (r : ℕ) :
    ProductModel r ≃ₗᵢ[ℂ] CoordinateModel (Fintype.card (PatchIndex r)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fintype.equivFin (PatchIndex r))

private theorem operator_continuous_from_columns (n : ℕ) (P : S4 → CoordinateOperator n)
    (hcol : ∀ j : Fin n,
      Continuous (fun p : S4 => P p (EuclideanSpace.basisFun (Fin n) ℂ j))) :
    Continuous P := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let column (j : Fin n) : CoordinateModel n →L[ℂ] CoordinateOperator n :=
    ContinuousLinearMap.smulRightL ℂ (CoordinateModel n) (CoordinateModel n)
      (EuclideanSpace.proj (𝕜 := ℂ) j)
  have hsum : Continuous (fun p : S4 => ∑ j : Fin n, column j (P p (b j))) :=
    continuous_finsetSum _ (fun j _ => (column j).continuous.comp (hcol j))
  have hrepr (p : S4) : P p = ∑ j : Fin n, column j (P p (b j)) := by
    apply ContinuousLinearMap.ext
    intro y
    have hy : (∑ j : Fin n, y j • b j) = y := by
      simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr y
    calc
      P p y = P p (∑ j : Fin n, y j • b j) := congrArg (P p) hy.symm
      _ = ∑ j : Fin n, y j • P p (b j) := by simp only [map_sum, map_smul]
      _ = (∑ j : Fin n, column j (P p (b j))) y := by
        simp only [ContinuousLinearMap.sum_apply, column, ContinuousLinearMap.smulRightL_apply_apply,
          ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]
  rw [show P = _ from funext hrepr]
  exact hsum

run_cmd recordBoundary "OPERATOR_COLUMNS_END"

section ChiralPair

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]

private theorem projector_from_pair (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] CoordinateModel n)
    (J : (p : S4) → CoordinateModel n →ₗ[ℂ] V p)
    (hLeft : ∀ (p : S4) (z : V p), J p (I p z) = z)
    (hAdj : ∀ (p : S4) (z : V p) (y : CoordinateModel n),
      inner ℂ (I p z) y = inner ℂ z (J p y))
    (hI : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, CoordinateModel n) ∞
      (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (hJ : ContMDiff ((𝓡 4).prod 𝓘(ℝ, CoordinateModel n)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × CoordinateModel n => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2))) :
    ∃ P : S4 → CoordinateOperator n, Continuous P ∧
      (∀ (p : S4) (y : CoordinateModel n), P p y = I p (J p y)) ∧
      (∀ (p : S4) (y : CoordinateModel n), ‖P p y‖ ≤ ‖y‖) ∧
      (∀ (p : S4) (y : CoordinateModel n), P p (P p y) = P p y) := by
  let P (p : S4) : CoordinateOperator n :=
    ((I p).toLinearMap.comp (J p)).toContinuousLinearMap
  have hP (p : S4) (y : CoordinateModel n) : P p y = I p (J p y) := rfl
  have hPJ (p : S4) (y : CoordinateModel n) : J p (P p y) = J p y := by
    rw [hP, hLeft]
  refine ⟨P, ?_, hP, ?_, ?_⟩
  · apply operator_continuous_from_columns n P
    intro j
    have hfix : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, CoordinateModel n)) ∞
        (fun p : S4 => (p, EuclideanSpace.basisFun (Fin n) ℂ j)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (hI.comp (hJ.comp hfix)).continuous
  · intro p y
    have hInner : inner ℂ (P p y) (P p y) = inner ℂ (P p y) y := by
      calc
        inner ℂ (P p y) (P p y) = inner ℂ (J p y) (J p (P p y)) :=
          hAdj p (J p y) (P p y)
        _ = inner ℂ (J p y) (J p y) := by rw [hPJ]
        _ = inner ℂ (P p y) y := (hAdj p (J p y) y).symm
    have hBound : ‖P p y‖ * ‖P p y‖ ≤ ‖P p y‖ * ‖y‖ := by
      rw [← pow_two, norm_sq_eq_re_inner (𝕜 := ℂ), hInner]
      exact re_inner_le_norm (𝕜 := ℂ) (P p y) y
    by_cases hz : ‖P p y‖ = 0
    · rw [hz]
      exact norm_nonneg _
    · have hPos : 0 < ‖P p y‖ := lt_of_le_of_ne (norm_nonneg _) (fun h => hz h.symm)
      apply (mul_le_mul_iff_left₀ hPos).mp
      simpa only [mul_comm ‖y‖ ‖P p y‖] using hBound
  · intro p y
    calc
      P p (P p y) = I p (J p (P p y)) := hP p (P p y)
      _ = I p (J p y) := by rw [hPJ p y]
      _ = P p y := (hP p y).symm

run_cmd recordBoundary "POINTWISE_PROJECTOR_END"

private theorem reindexed_pair (r : ℕ)
    (I₀ : (p : S4) → V p →ₗᵢ[ℂ] ProductModel r)
    (J₀ : (p : S4) → ProductModel r →ₗ[ℂ] V p)
    (hLeft : ∀ (p : S4) (z : V p), J₀ p (I₀ p z) = z)
    (hAdj : ∀ (p : S4) (z : V p) (y : ProductModel r),
      inner ℂ (I₀ p z) y = inner ℂ z (J₀ p y))
    (hI₀ : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, ProductModel r) ∞
      (fun q : Bundle.TotalSpace TensorModel V => I₀ q.proj q.snd))
    (hJ₀ : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ProductModel r)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × ProductModel r => Bundle.TotalSpace.mk' TensorModel y.1 (J₀ y.1 y.2))) :
    let n := Fintype.card (PatchIndex r)
    let model := CoordinateModel n
    ∃ (I : (p : S4) → V p →ₗᵢ[ℂ] model) (J : (p : S4) → model →ₗ[ℂ] V p)
      (P : S4 → CoordinateOperator n),
      (∀ (p : S4) (z : V p), J p (I p z) = z) ∧
      (∀ (p : S4) (z : V p) (y : model), inner ℂ (I p z) y = inner ℂ z (J p y)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
        (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) ∧
      Continuous P ∧ (∀ (p : S4) (y : model), P p y = I p (J p y)) ∧
      (∀ (p : S4) (y : model), ‖P p y‖ ≤ ‖y‖) ∧
      (∀ (p : S4) (y : model), P p (P p y) = P p y) := by
  intro n model
  let e := coordinateReindex r
  let I (p : S4) : V p →ₗᵢ[ℂ] model := e.toLinearIsometry.comp (I₀ p)
  let J (p : S4) : model →ₗ[ℂ] V p := (J₀ p).comp e.symm.toLinearEquiv.toLinearMap
  have hIval (p : S4) (z : V p) : I p z = e (I₀ p z) := rfl
  have hJval (p : S4) (y : model) : J p y = J₀ p (e.symm y) := rfl
  have hLeft' (p : S4) (z : V p) : J p (I p z) = z := by
    rw [hIval, hJval, e.symm_apply_apply, hLeft]
  have hAdj' (p : S4) (z : V p) (y : model) : inner ℂ (I p z) y = inner ℂ z (J p y) := by
    rw [hIval, hJval]
    calc
      inner ℂ (e (I₀ p z)) y = inner ℂ (e (I₀ p z)) (e (e.symm y)) := by
        rw [e.apply_symm_apply]
      _ = inner ℂ (I₀ p z) (e.symm y) := e.inner_map_map _ _
      _ = inner ℂ z (J₀ p (e.symm y)) := hAdj p z (e.symm y)
  let f : ProductModel r →L[ℝ] model := e.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let g : model →L[ℝ] ProductModel r :=
    e.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hI : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
      (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) :=
    f.contDiff.contMDiff.comp hI₀
  have hProd : ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, ProductModel r)) ∞
      (fun y : S4 × model => (y.1, e.symm y.2)) :=
    contMDiff_fst.prodMk (g.contDiff.contMDiff.comp contMDiff_snd)
  have hJ : ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) :=
    hJ₀.comp hProd
  obtain ⟨P, hP, hPval, hPnorm, hPidem⟩ := projector_from_pair n I J hLeft' hAdj' hI hJ
  exact ⟨I, J, P, hLeft', hAdj', hI, hJ, hP, hPval, hPnorm, hPidem⟩

end ChiralPair

run_cmd recordBoundary "REINDEXED_REAL_TOTAL_MAPS_END"

theorem exists_twisted_finite_coordinate_projectors :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∃ n : ℕ,
    let model := EuclideanSpace ℂ (Fin n);
    ∃ (Iplus : (p : S4) → TwistedPlus E p →ₗᵢ[ℂ] model)
      (Jplus : (p : S4) → model →ₗ[ℂ] TwistedPlus E p)
      (Iminus : (p : S4) → TwistedMinus E p →ₗᵢ[ℂ] model)
      (Jminus : (p : S4) → model →ₗ[ℂ] TwistedMinus E p)
      (Pplus Pminus : S4 → model →L[ℂ] model),
      (∀ (p : S4) (z : TwistedPlus E p), Jplus p (Iplus p z) = z) ∧
      (∀ (p : S4) (z : TwistedPlus E p) (y : model),
        inner ℂ (Iplus p z) y = inner ℂ z (Jplus p y)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
        (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => Iplus q.proj q.snd) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (Jplus y.1 y.2)) ∧
      Continuous Pplus ∧
      (∀ (p : S4) (y : model), Pplus p y = Iplus p (Jplus p y)) ∧
      (∀ (p : S4) (y : model), ‖Pplus p y‖ ≤ ‖y‖) ∧
      (∀ (p : S4) (y : model), Pplus p (Pplus p y) = Pplus p y) ∧
      (∀ (p : S4) (z : TwistedMinus E p), Jminus p (Iminus p z) = z) ∧
      (∀ (p : S4) (z : TwistedMinus E p) (y : model),
        inner ℂ (Iminus p z) y = inner ℂ z (Jminus p y)) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
        (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => Iminus q.proj q.snd) ∧
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (Jminus y.1 y.2)) ∧
      Continuous Pminus ∧
      (∀ (p : S4) (y : model), Pminus p y = Iminus p (Jminus p y)) ∧
      (∀ (p : S4) (y : model), ‖Pminus p y‖ ≤ ‖y‖) ∧
      (∀ (p : S4) (y : model), Pminus p (Pminus p y) = Pminus p y) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  obtain ⟨r, _a, _ρ, _hρ, _hSupp, _hNonneg, _hSquares, I₀plus, J₀plus, I₀minus, J₀minus,
      _hIvalPlus, _hJvalPlus, hLeftPlus, hAdjPlus, _hIvalMinus, _hJvalMinus,
      hLeftMinus, hAdjMinus, hI₀plus, hJ₀plus, hI₀minus, hJ₀minus⟩ :=
    S4TwistedPatchedIsometrySmooth.exists_twisted_patched_isometry_smooth E
  obtain ⟨Iplus, Jplus, Pplus, hLp, hAp, hIp, hJp, hPp, hValp, hNormp, hIdemp⟩ :=
    reindexed_pair (V := TwistedPlus E) r I₀plus J₀plus hLeftPlus hAdjPlus hI₀plus
      (by exact hJ₀plus)
  obtain ⟨Iminus, Jminus, Pminus, hLm, hAm, hIm, hJm, hPm, hValm, hNormm, hIdemm⟩ :=
    reindexed_pair (V := TwistedMinus E) r I₀minus J₀minus hLeftMinus hAdjMinus hI₀minus
      (by exact hJ₀minus)
  exact ⟨Fintype.card (PatchIndex r), Iplus, Jplus, Iminus, Jminus, Pplus, Pminus,
    hLp, hAp, hIp, hJp, hPp, hValp, hNormp, hIdemp,
    hLm, hAm, hIm, hJm, hPm, hValm, hNormm, hIdemm⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedFiniteCoordinateProjector
