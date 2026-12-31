import KnotHolonomy.ProofExecution20261113.S4RoundJetCoordinates
import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section

open Manifold Module MeasureTheory Set Filter
open KnotHolonomy.ProofExecution20261113
open scoped Manifold ENNReal Topology BigOperators InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4RoundMeasuredJetProjector

private abbrev S4 := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Blocks (n : ℕ) := PiLp 2 (fun _ : Fin 5 => Coordinates n)
private abbrev End (n : ℕ) := Coordinates n →L[ℂ] Coordinates n

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B239:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3912b318a655_B239_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B239" then
    IO.FS.withFile "B239_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def index (n : ℕ) : (Σ _ : Fin 5, Fin n) ≃ Fin (5 * n) :=
  (Equiv.sigmaEquivProd (Fin 5) (Fin n)).trans finProdFinEquiv

private def flatten (n : ℕ) : Blocks n ≃ₗᵢ[ℂ] Coordinates (5 * n) :=
  (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : Fin 5) (_ : Fin n) => ℂ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (index n))

private theorem flatten_apply (n : ℕ) (y : Blocks n) (i : Fin 5) (j : Fin n) :
    flatten n y (finProdFinEquiv (i, j)) = y i j := by
  rw [flatten, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
  change (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : Fin 5) (_ : Fin n) => ℂ)).symm
      y ((index n).symm (index n ⟨i, j⟩)) = y i j
  rw [Equiv.symm_apply_apply]
  rfl

private abbrev radialCoordinate (p : S4) (i : Fin 5) : ℝ :=
  inner ℝ (p : E5) (EuclideanSpace.single i (1 : ℝ))

private theorem radialCoordinate_continuous (i : Fin 5) :
    Continuous (fun p : S4 => (radialCoordinate p i : ℂ)) := by
  have heq : (fun p : S4 => radialCoordinate p i) =
      fun p : S4 => innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) (p : E5) := by
    funext p
    exact real_inner_comm (EuclideanSpace.single i (1 : ℝ)) (p : E5)
  have hReal : Continuous (fun p : S4 => radialCoordinate p i) := by
    rw [heq]
    exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp continuous_subtype_val
  exact Complex.ofRealCLM.continuous.comp hReal

private theorem radialCoordinate_complex_squares (p : S4) :
    (∑ i : Fin 5, (radialCoordinate p i : ℂ) * (radialCoordinate p i : ℂ)) = 1 := by
  have h : (∑ i : Fin 5, (radialCoordinate p i) ^ 2) = 1 :=
    (S4RoundJetCoordinates.round_projected_jet_coordinates ℂ p).1
  calc
    _ = Complex.ofRealHom (∑ i : Fin 5, (radialCoordinate p i) ^ 2) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [pow_two, map_mul, Complex.ofRealHom_eq_coe]
    _ = 1 := by rw [h, map_one]

run_cmd recordBoundary "FLATTEN_AND_RADIAL_COORDINATES_END"

private def blockMap (n : ℕ) {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (f : Fin 5 → M →L[ℂ] Coordinates n) : M →L[ℂ] Blocks n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 5 => Coordinates n)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

private theorem blockMap_apply (n : ℕ) {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (f : Fin 5 → M →L[ℂ] Coordinates n) (x : M) (i : Fin 5) :
    blockMap n f x i = f i x := rfl

private def radialLift (n : ℕ) (p : S4) : Coordinates n →L[ℂ] Blocks n :=
  blockMap n (fun i => (radialCoordinate p i : ℂ) • ContinuousLinearMap.id ℂ (Coordinates n))

private def radialSum (n : ℕ) (p : S4) : Blocks n →L[ℂ] Coordinates n :=
  ∑ i : Fin 5, (radialCoordinate p i : ℂ) • PiLp.proj 2 (fun _ : Fin 5 => Coordinates n) i

private theorem radialLift_apply (n : ℕ) (p : S4) (x : Coordinates n) (i : Fin 5) :
    radialLift n p x i = (radialCoordinate p i : ℂ) • x := rfl

private theorem radialSum_apply (n : ℕ) (p : S4) (y : Blocks n) :
    radialSum n p y = ∑ i : Fin 5, (radialCoordinate p i : ℂ) • y i := by
  simp only [radialSum, sum_apply, smul_apply, PiLp.proj_apply]

private theorem radialSum_lift (n : ℕ) (p : S4) (x : Coordinates n) :
    radialSum n p (radialLift n p x) = x := by
  calc
    _ = (∑ i : Fin 5, (radialCoordinate p i : ℂ) * (radialCoordinate p i : ℂ)) • x := by
      simp only [radialSum_apply, radialLift_apply, Finset.sum_smul, mul_smul]
    _ = x := by rw [radialCoordinate_complex_squares, one_smul]

private theorem radialLift_adjoint (n : ℕ) (p : S4) (x : Coordinates n) (y : Blocks n) :
    inner ℂ (radialLift n p x) y = inner ℂ x (radialSum n p y) := by
  rw [PiLp.inner_apply, radialSum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [radialLift_apply, inner_smul_left, inner_smul_right, starRingEnd_apply,
    Complex.star_def, Complex.conj_ofReal]

private def eraseRadial (n : ℕ) (p : S4) : Blocks n →L[ℂ] Blocks n :=
  ContinuousLinearMap.id ℂ (Blocks n) - (radialLift n p).comp (radialSum n p)

private theorem eraseRadial_apply (n : ℕ) (p : S4) (y : Blocks n) :
    eraseRadial n p y = y - radialLift n p (radialSum n p y) := rfl

private theorem eraseRadial_at (n : ℕ) (p : S4) (y : Blocks n) (i : Fin 5) :
    eraseRadial n p y i = y i - (radialCoordinate p i : ℂ) • radialSum n p y := rfl

private theorem eraseRadial_radialSum (n : ℕ) (p : S4) (y : Blocks n) :
    radialSum n p (eraseRadial n p y) = 0 := by
  rw [eraseRadial_apply, map_sub, radialSum_lift, sub_self]

private theorem eraseRadial_fixed_iff (n : ℕ) (p : S4) (y : Blocks n) :
    eraseRadial n p y = y ↔ radialSum n p y = 0 := by
  constructor
  · intro h
    simpa only [h] using eraseRadial_radialSum n p y
  · intro h
    rw [eraseRadial_apply, h, map_zero, sub_zero]

private theorem eraseRadial_norm (n : ℕ) (p : S4) (y : Blocks n) :
    ‖eraseRadial n p y‖ ≤ ‖y‖ := by
  let z := radialLift n p (radialSum n p y)
  have hOrth : inner ℂ z (eraseRadial n p y) = 0 := by
    change inner ℂ (radialLift n p (radialSum n p y)) (eraseRadial n p y) = 0
    rw [radialLift_adjoint, eraseRadial_radialSum, inner_zero_right]
  have hAdd : z + eraseRadial n p y = y := by
    rw [eraseRadial_apply]
    change z + (y - z) = y
    rw [add_comm, sub_add_cancel]
  have hSq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
    z (eraseRadial n p y) hOrth
  rw [hAdd] at hSq
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  simp only [pow_two]
  rw [hSq]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

run_cmd recordBoundary "RADIAL_COMPLEMENT_END"

private def blockProject (n : ℕ) (A : End n) : Blocks n →L[ℂ] Blocks n :=
  blockMap n (fun i => A.comp (PiLp.proj 2 (fun _ : Fin 5 => Coordinates n) i))

private theorem blockProject_apply (n : ℕ) (A : End n) (y : Blocks n) (i : Fin 5) :
    blockProject n A y i = A (y i) := rfl

private theorem blockProject_norm (n : ℕ) (A : End n)
    (h : ∀ x : Coordinates n, ‖A x‖ ≤ ‖x‖) (y : Blocks n) :
    ‖blockProject n A y‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 5 => Coordinates n) (blockProject n A y),
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin 5 => Coordinates n) y]
  simp only [blockProject_apply]
  exact Finset.sum_le_sum fun i _ =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (h (y i))

private theorem blockProject_fixed_iff (n : ℕ) (A : End n) (y : Blocks n) :
    blockProject n A y = y ↔ ∀ i : Fin 5, A (y i) = y i := by
  constructor
  · intro h i
    exact congrArg (fun z : Blocks n => z i) h
  · intro h
    exact PiLp.ext h

private theorem blockProject_commute (n : ℕ) (p : S4) (A : End n) (y : Blocks n) :
    blockProject n A (eraseRadial n p y) = eraseRadial n p (blockProject n A y) := by
  have hSum : radialSum n p (blockProject n A y) = A (radialSum n p y) := by
    simp only [radialSum_apply, blockProject_apply, map_sum, map_smul]
  apply PiLp.ext
  intro i
  simp only [blockProject_apply, eraseRadial_at, map_sub, map_smul, hSum]

private theorem operator_continuous_from_columns (n : ℕ) (A : S4 → End n)
    (hcol : ∀ j : Fin n, Continuous (fun p : S4 => A p (EuclideanSpace.basisFun (Fin n) ℂ j))) :
    Continuous A := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let column (j : Fin n) : Coordinates n →L[ℂ] End n :=
    ContinuousLinearMap.smulRightL ℂ (Coordinates n) (Coordinates n) (EuclideanSpace.proj (𝕜 := ℂ) j)
  have hsum : Continuous (fun p : S4 => ∑ j : Fin n, column j (A p (b j))) :=
    continuous_finsetSum _ (fun j _ => (column j).continuous.comp (hcol j))
  have hrepr (p : S4) : A p = ∑ j : Fin n, column j (A p (b j)) := by
    apply ContinuousLinearMap.ext
    intro y
    have hy : (∑ j : Fin n, y j • b j) = y := by
      simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr y
    calc
      A p y = A p (∑ j : Fin n, y j • b j) := congrArg (A p) hy.symm
      _ = ∑ j : Fin n, y j • A p (b j) := by simp only [map_sum, map_smul]
      _ = (∑ j : Fin n, column j (A p (b j))) y := by
        simp only [sum_apply, column, ContinuousLinearMap.smulRightL_apply_apply,
          ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]
  rw [show A = _ from funext hrepr]
  exact hsum

private theorem block_action_continuous (n : ℕ) (P : S4 → End n) (hP : Continuous P)
    (y : Blocks n) :
    Continuous (fun p : S4 => blockProject n (P p) (eraseRadial n p y)) := by
  have hR : Continuous (fun p : S4 => radialSum n p y) := by
    simp only [radialSum_apply]
    exact continuous_finsetSum _ (fun i _ => (radialCoordinate_continuous i).smul continuous_const)
  have hCoord (i : Fin 5) :
      Continuous (fun p : S4 => blockProject n (P p) (eraseRadial n p y) i) := by
    simp only [blockProject_apply, eraseRadial_at]
    exact hP.clm_apply (continuous_const.sub ((radialCoordinate_continuous i).smul hR))
  let pack := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 5 => Coordinates n)).symm
  exact pack.continuous.comp (continuous_pi hCoord)

run_cmd recordBoundary "BLOCK_PROJECTOR_CONTINUITY_END"


theorem exists_round_measured_jet_projector :
    ∀ (n : ℕ)
      (P : S4StereographicMetric.S4 → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      Continuous P →
      (∀ p (v : EuclideanSpace ℂ (Fin n)), ‖P p v‖ ≤ ‖v‖) →
      (∀ p (v : EuclideanSpace ℂ (Fin n)), P p (P p v) = P p v) →
      let V := EuclideanSpace ℂ (Fin n);
      let B := PiLp 2 (fun _ : Fin 5 => V);
      let W := EuclideanSpace ℂ (Fin (5 * n));
      let c := fun (p : S4StereographicMetric.S4) (i : Fin 5) =>
        inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ));
      ∃ (e : B ≃ₗᵢ[ℂ] W) (K : S4StereographicMetric.S4 → W →L[ℂ] W),
        (∀ (y : B) (i : Fin 5) (j : Fin n), e y (finProdFinEquiv (i, j)) = y i j) ∧
        ∃ (hK : Continuous K) (hNorm : ∀ p (x : W), ‖K p x‖ ≤ ‖x‖),
          (∀ p (y : B) (i : Fin 5),
            e.symm (K p (e y)) i =
              P p (y i - (c p i : ℂ) • (∑ j : Fin 5, (c p j : ℂ) • y j))) ∧
          (∀ p (x : W), K p (K p x) = K p x) ∧
          (∀ p (y : B), K p (e y) = e y ↔
            (∀ i : Fin 5, P p (y i) = y i) ∧ (∑ i : Fin 5, (c p i : ℂ) • y i) = 0) ∧
          let Q := S4RoundL2Projection.roundL2FieldOperator (5 * n) K hK hNorm;
          ‖Q‖ ≤ 1 ∧
          (∀ f : Lp W 2 S4RoundVolume.roundVolume, Q (Q f) = Q f) ∧
          IsClosed (Set.range Q) ∧
          (∀ f : Lp W 2 S4RoundVolume.roundVolume,
            (fun p : S4StereographicMetric.S4 => Q f p) =ᵐ[S4RoundVolume.roundVolume]
              (fun p : S4StereographicMetric.S4 => K p (f p))) ∧
          (∀ f : Lp W 2 S4RoundVolume.roundVolume,
            f ∈ Set.range Q ↔
              ∀ᵐ p ∂S4RoundVolume.roundVolume,
                (∀ i : Fin 5, P p (e.symm (f p) i) = e.symm (f p) i) ∧
                  (∑ i : Fin 5, (c p i : ℂ) • e.symm (f p) i) = 0) := by
  intro n P hP hPnorm hPidem
  let e := flatten n
  let U (p : S4) := blockProject n (P p)
  let T (p : S4) := eraseRadial n p
  let K (p : S4) : End (5 * n) :=
    e.toLinearIsometry.toContinuousLinearMap.comp
      ((U p).comp ((T p).comp e.symm.toLinearIsometry.toContinuousLinearMap))
  have hKApply (p : S4) (x : Coordinates (5 * n)) :
      K p x = e (U p (T p (e.symm x))) := rfl
  have hKOnBlocks (p : S4) (y : Blocks n) :
      K p (e y) = e (U p (T p y)) := by
    rw [hKApply, e.symm_apply_apply]
  have hK : Continuous K := by
    apply operator_continuous_from_columns
    intro j
    let y := e.symm (EuclideanSpace.basisFun (Fin (5 * n)) ℂ j)
    have hCont := block_action_continuous n P hP y
    simpa only [hKApply, Function.comp_def, y, U, T] using e.continuous.comp hCont
  have hNorm (p : S4) (x : Coordinates (5 * n)) : ‖K p x‖ ≤ ‖x‖ := by
    rw [hKApply, e.norm_map]
    calc
      _ ≤ ‖T p (e.symm x)‖ := blockProject_norm n (P p) (hPnorm p) _
      _ ≤ ‖e.symm x‖ := eraseRadial_norm n p _
      _ = _ := e.symm.norm_map x
  have hUIdem (p : S4) (y : Blocks n) : U p (U p y) = U p y := by
    apply PiLp.ext
    intro i
    simp only [U, blockProject_apply, hPidem]
  have hTIdem (p : S4) (y : Blocks n) : T p (T p y) = T p y :=
    (eraseRadial_fixed_iff n p (T p y)).2 (eraseRadial_radialSum n p y)
  have hComm (p : S4) (y : Blocks n) : U p (T p y) = T p (U p y) :=
    blockProject_commute n p (P p) y
  have hIdem (p : S4) (x : Coordinates (5 * n)) : K p (K p x) = K p x := by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [hKOnBlocks p y, hKOnBlocks p (U p (T p y)), ← hComm p (T p y), hTIdem, hUIdem]
  have hJointFixed (p : S4) (y : Blocks n) :
      U p (T p y) = y ↔ U p y = y ∧ T p y = y := by
    constructor
    · intro h
      constructor
      · calc
          U p y = U p (U p (T p y)) := congrArg (U p) h.symm
          _ = U p (T p y) := hUIdem p (T p y)
          _ = y := h
      · calc
          T p y = T p (U p (T p y)) := congrArg (T p) h.symm
          _ = U p (T p (T p y)) := (hComm p (T p y)).symm
          _ = y := by rw [hTIdem, h]
    · rintro ⟨hu, ht⟩
      rw [ht, hu]
  have hFixed (p : S4) (y : Blocks n) :
      K p (e y) = e y ↔
        (∀ i : Fin 5, P p (y i) = y i) ∧
          (∑ i : Fin 5, (radialCoordinate p i : ℂ) • y i) = 0 := by
    rw [hKOnBlocks]
    have hEq : e (U p (T p y)) = e y ↔ U p (T p y) = y :=
      ⟨fun h => e.injective h, fun h => congrArg (fun z : Blocks n => e z) h⟩
    rw [hEq, hJointFixed]
    exact and_congr (blockProject_fixed_iff n (P p) y)
      ((eraseRadial_fixed_iff n p y).trans (by rw [radialSum_apply]))
  have hFormula (p : S4) (y : Blocks n) (i : Fin 5) :
      e.symm (K p (e y)) i =
        P p (y i - (radialCoordinate p i : ℂ) • (∑ j : Fin 5, (radialCoordinate p j : ℂ) • y j)) := by
    rw [hKOnBlocks, e.symm_apply_apply]
    change blockProject n (P p) (eraseRadial n p y) i = _
    rw [blockProject_apply, eraseRadial_at, radialSum_apply]
  refine ⟨e, K, flatten_apply n, hK, hNorm, hFormula, hIdem, hFixed, ?_⟩
  have hMeasured := S4RoundL2Projection.roundL2FieldOperator_projection (5 * n) K hK hNorm hIdem
  refine ⟨hMeasured.1, hMeasured.2.1, hMeasured.2.2.1,
    S4RoundL2Projection.roundL2FieldOperator_value (5 * n) K hK hNorm, ?_⟩
  intro f
  rw [hMeasured.2.2.2 f]
  constructor
  · intro h
    filter_upwards [h] with p hp
    exact (hFixed p (e.symm (f p))).1 (by simpa only [e.apply_symm_apply] using hp)
  · intro h
    filter_upwards [h] with p hp
    simpa only [e.apply_symm_apply] using (hFixed p (e.symm (f p))).2 hp

run_cmd recordBoundary "MEASURED_PROJECTOR_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4RoundMeasuredJetProjector

-- The contract's generated namespace can also see the project namespace Topology.
set_option linter.ambiguousOpen false

