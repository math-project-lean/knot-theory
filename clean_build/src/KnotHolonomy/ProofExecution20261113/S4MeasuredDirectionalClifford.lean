import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4RoundJetCoordinates
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4MeasuredDirectionalClifford

universe u

open Set
open Bundle
open Manifold
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open Function
open MeasureTheory
open Filter
open KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B250:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9e6298cb6952_B250_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B250" then
    IO.FS.withFile "B250_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"




private abbrev S4 := S4StereographicMetric.S4
private abbrev CoordinateModel (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev CoordinateOperator (n : ℕ) := CoordinateModel n →L[ℂ] CoordinateModel n
private abbrev μ := S4RoundVolume.roundVolume
private abbrev Measured (n : ℕ) := Lp (CoordinateModel n) 2 μ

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


run_cmd recordBoundary "FINITE_OPERATOR_COLUMNS_END"

private theorem norm_le_of_scaled_square {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = r * b ^ 2) (hr : r ≤ 1) : a ≤ b := by
  apply (sq_le_sq₀ ha hb).mp
  rw [h]
  exact mul_le_of_le_one_left (sq_nonneg b) hr

private theorem restricted_field (n : ℕ) (R : Submodule ℂ (Measured n))
    (P M : S4 → CoordinateOperator n)
    (hP : Continuous P) (bP : ∀ (p : S4) (y : CoordinateModel n), ‖P p y‖ ≤ ‖y‖)
    (hM : Continuous M) (bM : ∀ (p : S4) (y : CoordinateModel n), ‖M p y‖ ≤ ‖y‖)
    (hId : ∀ (p : S4) (y : CoordinateModel n), P p (P p y) = P p y)
    (hFixed : ∀ (p : S4) (y : CoordinateModel n), P p (M p y) = M p y) :
    let S := LinearMap.range (roundL2FieldOperator n P hP bP).toLinearMap;
    ∃ T : R →L[ℂ] S,
      (∀ f : R, (T f).1 = roundL2FieldOperator n M hM bM f.1) ∧
      (∀ f : R, ‖T f‖ ≤ ‖f‖) ∧
      (∀ f : R, (fun p : S4 => (T f).1 p) =ᵐ[μ] fun p : S4 => M p (f.1 p)) := by
  let Q := roundL2FieldOperator n P hP bP
  let S := LinearMap.range Q.toLinearMap
  let L := roundL2FieldOperator n M hM bM
  have hRange := (roundL2FieldOperator_projection n P hP bP hId).2.2.2
  have hValue (f : Measured n) :
      (fun p : S4 => L f p) =ᵐ[μ] fun p : S4 => M p (f p) :=
    roundL2FieldOperator_value n M hM bM f
  have hInto (f : R) : L f.1 ∈ S := by
    have hPoint : (fun p : S4 => P p (L f.1 p)) =ᵐ[μ] fun p : S4 => L f.1 p := by
      filter_upwards [hValue f.1] with p hp
      change P p (L f.1 p) = L f.1 p
      rw [hp, hFixed]
    obtain ⟨g, hg⟩ := (hRange (L f.1)).2 hPoint
    exact ⟨g, hg⟩
  let T : R →L[ℂ] S := (L.domRestrict R).codRestrict S hInto
  refine ⟨T, fun _ => rfl, ?_, ?_⟩
  · intro f
    change ‖L f.1‖ ≤ ‖f.1‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hValue f.1] with p hp
    change ‖L f.1 p‖ ≤ ‖f.1 p‖
    rw [hp]
    exact bM p (f.1 p)
  · intro f
    exact hValue f.1

run_cmd recordBoundary "ROUND_L2_RESTRICTION_END"

theorem round_measured_directional_clifford_fields :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (n : ℕ),
    let C := EuclideanSpace ℂ (Fin n);
    ∀ (Iplus : (p : S4) → TwistedPlus E p →ₗᵢ[ℂ] C)
      (Jplus : (p : S4) → C →ₗ[ℂ] TwistedPlus E p)
      (Iminus : (p : S4) → TwistedMinus E p →ₗᵢ[ℂ] C)
      (Jminus : (p : S4) → C →ₗ[ℂ] TwistedMinus E p)
      (Pplus Pminus : S4 → C →L[ℂ] C)
      (cPlus : Continuous Pplus)
      (bPlus : ∀ (p : S4) (y : C), ‖Pplus p y‖ ≤ ‖y‖)
      (cMinus : Continuous Pminus)
      (bMinus : ∀ (p : S4) (y : C), ‖Pminus p y‖ ≤ ‖y‖),
    (∀ (p : S4) (z : TwistedPlus E p), Jplus p (Iplus p z) = z) →
    (∀ (p : S4) (z : TwistedMinus E p), Jminus p (Iminus p z) = z) →
    (∀ (p : S4) (y : C), Pplus p y = Iplus p (Jplus p y)) →
    (∀ (p : S4) (y : C), Pminus p y = Iminus p (Jminus p y)) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
      (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => Iplus q.proj q.snd) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
      (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => Iminus q.proj q.snd) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (Jplus y.1 y.2)) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (Jminus y.1 y.2)) →
    let μ := S4RoundVolume.roundVolume;
    let Qplus := roundL2FieldOperator n Pplus cPlus bPlus;
    let Qminus := roundL2FieldOperator n Pminus cMinus bMinus;
    let Rplus := LinearMap.range Qplus.toLinearMap;
    let Rminus := LinearMap.range Qminus.toLinearMap;
    ∀ (i : Fin 5),
      let X := fun p : S4 =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
      ∃ (Mplus Mminus : S4 → C →L[ℂ] C)
        (hMplus : Continuous Mplus) (hMminus : Continuous Mminus)
        (bMplus : ∀ (p : S4) (y : C), ‖Mplus p y‖ ≤ ‖y‖)
        (bMminus : ∀ (p : S4) (y : C), ‖Mminus p y‖ ≤ ‖y‖),
        (∀ (p : S4) (y : C), Mplus p y =
          Iminus p (S4TwistedClifford.twistedCliffordPlus E p (X p) (Jplus p y))) ∧
        (∀ (p : S4) (y : C), Mminus p y =
          Iplus p (S4TwistedClifford.twistedCliffordMinus E p (X p) (Jminus p y))) ∧
        (∀ (p : S4) (y : C), Pminus p (Mplus p y) = Mplus p y) ∧
        (∀ (p : S4) (y : C), Pplus p (Mminus p y) = Mminus p y) ∧
        ∃ (Tplus : Rplus →L[ℂ] Rminus) (Tminus : Rminus →L[ℂ] Rplus),
          (∀ f : Rplus, (Tplus f).1 = roundL2FieldOperator n Mplus hMplus bMplus f.1) ∧
          (∀ f : Rminus, (Tminus f).1 = roundL2FieldOperator n Mminus hMminus bMminus f.1) ∧
          (∀ f : Rplus, ‖Tplus f‖ ≤ ‖f‖) ∧
          (∀ f : Rminus, ‖Tminus f‖ ≤ ‖f‖) ∧
          (∀ f : Rplus, (fun p : S4 => (Tplus f).1 p) =ᵐ[μ] fun p : S4 => Mplus p (f.1 p)) ∧
          (∀ f : Rminus, (fun p : S4 => (Tminus f).1 p) =ᵐ[μ] fun p : S4 => Mminus p (f.1 p)) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro n Iplus Jplus Iminus Jminus Pplus Pminus cPlus bPlus cMinus bMinus
    hLeftPlus hLeftMinus hPplus hPminus hIplus hIminus hJplus hJminus i
  let X (p : S4) := S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
  let C := CoordinateModel n
  let Mplus (p : S4) : CoordinateOperator n :=
    (((Iminus p).toLinearMap.comp
      (S4TwistedClifford.twistedCliffordPlus E p (X p)).toLinearMap).comp
      (Jplus p)).toContinuousLinearMap
  let Mminus (p : S4) : CoordinateOperator n :=
    (((Iplus p).toLinearMap.comp
      (S4TwistedClifford.twistedCliffordMinus E p (X p)).toLinearMap).comp
      (Jminus p)).toContinuousLinearMap
  have hMplusValue (p : S4) (y : C) : Mplus p y =
      Iminus p (S4TwistedClifford.twistedCliffordPlus E p (X p) (Jplus p y)) := rfl
  have hMminusValue (p : S4) (y : C) : Mminus p y =
      Iplus p (S4TwistedClifford.twistedCliffordMinus E p (X p) (Jminus p y)) := rfl
  have hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 p (X p)) :=
    S4TwistedDiracSmooth.projected_constant_field_smooth (EuclideanSpace.single i (1 : ℝ))
  have hColumn (j : Fin n) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C)) ∞
      (fun p : S4 => (p, EuclideanSpace.basisFun (Fin n) ℂ j)) :=
    contMDiff_id.prodMk contMDiff_const
  have hMplus : Continuous Mplus := by
    apply operator_continuous_from_columns n
    intro j
    have hSection := hJplus.comp (hColumn j)
    have hAction := S4TwistedCliffordSmooth.twisted_clifford_smooth_section_apply.1 E X
      (fun p => Jplus p (EuclideanSpace.basisFun (Fin n) ℂ j)) hX hSection
    exact (hIminus.comp hAction).continuous
  have hMminus : Continuous Mminus := by
    apply operator_continuous_from_columns n
    intro j
    have hSection := hJminus.comp (hColumn j)
    have hAction := S4TwistedCliffordSmooth.twisted_clifford_smooth_section_apply.2 E X
      (fun p => Jminus p (EuclideanSpace.basisFun (Fin n) ℂ j)) hX hSection
    exact (hIplus.comp hAction).continuous
  have hLength (p : S4) : S4StereographicMetric.roundInner p (X p) (X p) ≤ 1 := by
    have hDiag : S4StereographicMetric.roundInner p (X p) (X p) =
        1 - (inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
      simpa [X, pow_two] using
        (S4RoundJetCoordinates.round_projected_jet_coordinates ℂ p).2.1 i i
    rw [hDiag]
    exact sub_le_self _ (sq_nonneg _)
  have hJplusNorm (p : S4) (y : C) : ‖Jplus p y‖ ≤ ‖y‖ := by
    simpa only [hPplus, LinearIsometry.norm_map] using bPlus p y
  have hJminusNorm (p : S4) (y : C) : ‖Jminus p y‖ ≤ ‖y‖ := by
    simpa only [hPminus, LinearIsometry.norm_map] using bMinus p y
  have bMplus (p : S4) (y : C) : ‖Mplus p y‖ ≤ ‖y‖ := by
    rw [hMplusValue, LinearIsometry.norm_map]
    exact (norm_le_of_scaled_square (norm_nonneg _) (norm_nonneg _)
      (S4TwistedClifford.twisted_clifford_norm_square.1 E p (X p) (Jplus p y)) (hLength p)).trans
      (hJplusNorm p y)
  have bMminus (p : S4) (y : C) : ‖Mminus p y‖ ≤ ‖y‖ := by
    rw [hMminusValue, LinearIsometry.norm_map]
    exact (norm_le_of_scaled_square (norm_nonneg _) (norm_nonneg _)
      (S4TwistedClifford.twisted_clifford_norm_square.2 E p (X p) (Jminus p y)) (hLength p)).trans
      (hJminusNorm p y)
  have hFixedPlus (p : S4) (y : C) : Pminus p (Mplus p y) = Mplus p y := by
    rw [hMplusValue, hPminus, hLeftMinus]
  have hFixedMinus (p : S4) (y : C) : Pplus p (Mminus p y) = Mminus p y := by
    rw [hMminusValue, hPplus, hLeftPlus]
  have hIdPlus (p : S4) (y : C) : Pplus p (Pplus p y) = Pplus p y := by
    calc
      Pplus p (Pplus p y) = Iplus p (Jplus p (Pplus p y)) := hPplus p (Pplus p y)
      _ = Iplus p (Jplus p y) := by rw [hPplus p y, hLeftPlus]
      _ = Pplus p y := (hPplus p y).symm
  have hIdMinus (p : S4) (y : C) : Pminus p (Pminus p y) = Pminus p y := by
    calc
      Pminus p (Pminus p y) = Iminus p (Jminus p (Pminus p y)) := hPminus p (Pminus p y)
      _ = Iminus p (Jminus p y) := by rw [hPminus p y, hLeftMinus]
      _ = Pminus p y := (hPminus p y).symm
  let Rplus := LinearMap.range (roundL2FieldOperator n Pplus cPlus bPlus).toLinearMap
  let Rminus := LinearMap.range (roundL2FieldOperator n Pminus cMinus bMinus).toLinearMap
  obtain ⟨Tplus, hTplus, hBNplus, hAEplus⟩ :=
    restricted_field n Rplus Pminus Mplus cMinus bMinus hMplus bMplus hIdMinus hFixedPlus
  obtain ⟨Tminus, hTminus, hBNminus, hAEminus⟩ :=
    restricted_field n Rminus Pplus Mminus cPlus bPlus hMminus bMminus hIdPlus hFixedMinus
  exact ⟨Mplus, Mminus, hMplus, hMminus, bMplus, bMminus, hMplusValue, hMminusValue,
    hFixedPlus, hFixedMinus, Tplus, Tminus, hTplus, hTminus, hBNplus, hBNminus, hAEplus, hAEminus⟩

run_cmd recordBoundary "BOTH_ACTUAL_DIRECTIONAL_CLIFFORD_FIELDS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4MeasuredDirectionalClifford
