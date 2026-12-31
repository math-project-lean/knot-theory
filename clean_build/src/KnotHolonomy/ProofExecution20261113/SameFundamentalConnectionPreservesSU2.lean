import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Normed.Module.Alternating.Basic


noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalConnectionPreservesSU2

universe u v

open Set Filter Manifold Bundle
open scoped Topology Manifold ContDiff Matrix.Norms.Operator InnerProductSpace Matrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B554:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_450261a0f819_B554_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B554" then
    IO.FS.withFile "B554_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Model := EuclideanSpace ℝ (Fin 4)
private abbrev Fiber := EuclideanSpace ℂ (Fin 2)
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev action (C : Mat) : Fiber →ₗ[ℂ] Fiber := Matrix.toEuclideanLin C

private def detPair (s t : Fiber) : ℂ := s 0 * t 1 - s 1 * t 0

private theorem innerTwo (s t : Fiber) :
    inner ℂ s t = star (s 0) * t 0 + star (s 1) * t 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply']
  rfl

private theorem innerDot (s t : Fiber) :
    inner ℂ s t = star (WithLp.ofLp s) ⬝ᵥ WithLp.ofLp t := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℂ (s j) (t j) = star (s j) * t j
  exact RCLike.inner_apply' _ _

private theorem unitaryInner (C : Mat) (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (s t : Fiber) : inner ℂ (action C s) (action C t) = inner ℂ s t := by
  rw [innerDot, innerDot]
  change star (C *ᵥ WithLp.ofLp s) ⬝ᵥ (C *ᵥ WithLp.ofLp t) =
    star (WithLp.ofLp s) ⬝ᵥ WithLp.ofLp t
  have hu : C.conjTranspose * C = 1 := Matrix.mem_unitaryGroup_iff'.mp hC
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]

private theorem unitDet (C : Mat) (hC : C.det = 1) (s t : Fiber) :
    detPair (action C s) (action C t) = detPair s t := by
  let rows (v w : Fiber) : Mat := fun i j => (![v,w] i) j
  have hRows : rows (action C s) (action C t) = rows s t * C.transpose := by
    ext i j
    fin_cases i
    · change (C *ᵥ WithLp.ofLp s) j = (WithLp.ofLp s ᵥ* C.transpose) j
      exact congrFun (Matrix.vecMul_transpose C (WithLp.ofLp s)).symm j
    · change (C *ᵥ WithLp.ofLp t) j = (WithLp.ofLp t ᵥ* C.transpose) j
      exact congrFun (Matrix.vecMul_transpose C (WithLp.ofLp t)).symm j
  have hDet (v w : Fiber) : (rows v w).det = detPair v w := Matrix.det_fin_two _
  rw [← hDet (action C s) (action C t), ← hDet s t, hRows, Matrix.det_mul,
    Matrix.det_transpose, hC, mul_one]

private theorem actionEntry (C : Mat) (s : Fiber) (j : Fin 2) :
    (action C s) j = C j 0 * s 0 + C j 1 * s 1 := by
  change (C *ᵥ WithLp.ofLp s) j = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem innerAdjoint (C : Mat) (s t : Fiber) :
    inner ℂ (action C s) t = inner ℂ s (action C.conjTranspose t) := by
  rw [innerDot, innerDot]
  change star (C *ᵥ WithLp.ofLp s) ⬝ᵥ WithLp.ofLp t =
    star (WithLp.ofLp s) ⬝ᵥ (C.conjTranspose *ᵥ WithLp.ofLp t)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

private theorem skewInner (C : Mat) (hC : C.conjTranspose + C = 0) (s t ds dt : Fiber) :
    inner ℂ (ds + action C s) t + inner ℂ s (dt + action C t) =
      inner ℂ ds t + inner ℂ s dt := by
  have hAdj : C.conjTranspose = -C := by
    calc
      C.conjTranspose = C.conjTranspose + C - C := by abel
      _ = -C := by rw [hC, zero_sub]
  have hNeg : action (-C) t = -(action C t) := by
    unfold action
    rw [map_neg, LinearMap.neg_apply]
  rw [inner_add_left, inner_add_right, innerAdjoint, hAdj, hNeg, inner_neg_right]
  abel

private theorem traceZeroDet (C : Mat) (hC : Matrix.trace C = 0) (s t ds dt : Fiber) :
    detPair (ds + action C s) t + detPair s (dt + action C t) =
      detPair ds t + detPair s dt := by
  have hTrace (v w : Fiber) :
      detPair (action C v) w + detPair v (action C w) =
        Matrix.trace C * detPair v w := by
    simp only [detPair, actionEntry, Matrix.trace_fin_two]
    ring
  have hLeft (v w z : Fiber) :
      detPair (v + w) z = detPair v z + detPair w z := by
    simp only [detPair, PiLp.add_apply]
    ring
  have hRight (v w z : Fiber) :
      detPair v (w + z) = detPair v w + detPair v z := by
    simp only [detPair, PiLp.add_apply]
    ring
  rw [hLeft, hRight]
  calc
    _ = (detPair ds t + detPair s dt) +
        (detPair (action C s) t + detPair s (action C t)) := by abel
    _ = _ := by rw [hTrace, hC, zero_mul, add_zero]

run_cmd recordBoundary "SPECIAL_UNITARY_AND_LIE_ALGEBRA_IDENTITIES"

private theorem derivativeInChart {X : Type u} [TopologicalSpace X] [ChartedSpace Model X]
    (x : X) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {L : Model →L[ℝ] Y} :
    HasMFDerivAt 𝓘(ℝ, Model) 𝓘(ℝ, Y) f x L ↔
      ContinuousAt f x ∧
      HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, Model) x).symm) L (extChartAt 𝓘(ℝ, Model) x x) := by
  simp only [HasMFDerivAt, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp, ModelWithCorners.range_eq_univ,
    hasFDerivWithinAt_univ]
  rfl

private theorem chartPairDerivative {X : Type u} [TopologicalSpace X]
    [ChartedSpace Model X] [IsManifold 𝓘(ℝ, Model) ∞ X]
    (s t : X → Fiber) (x : X)
    (hs : MDifferentiableAt 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) s x)
    (ht : MDifferentiableAt 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) t x)
    (g k : X → ℂ)
    (hg : g =ᶠ[𝓝 x] fun y => inner ℂ (s y) (t y))
    (hk : k =ᶠ[𝓝 x] fun y => detPair (s y) (t y))
    (v : Model) :
    let ds : Fiber := (mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) s x) v
    let dt : Fiber := (mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) t x) v
    mvfderiv 𝓘(ℝ, Model) g x v = inner ℂ ds (t x) + inner ℂ (s x) dt ∧
    mvfderiv 𝓘(ℝ, Model) k x v = detPair ds (t x) + detPair (s x) dt := by
  let chart := extChartAt 𝓘(ℝ, Model) x
  let y := chart x
  let ds : Model →L[ℝ] Fiber := mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) s x
  let dt : Model →L[ℝ] Fiber := mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Fiber) t x
  let p (j : Fin 2) : Fiber →L[ℝ] ℂ := (EuclideanSpace.proj j).restrictScalars ℝ
  have hS : HasFDerivAt (s ∘ chart.symm) ds y := (derivativeInChart x |>.mp hs.hasMFDerivAt).2
  have hT : HasFDerivAt (t ∘ chart.symm) dt y := (derivativeInChart x |>.mp ht.hasMFDerivAt).2
  have hSCoordinate (j : Fin 2) :
      HasFDerivAt (fun z => s (chart.symm z) j) ((p j).comp ds) y :=
    (p j).hasFDerivAt.comp y hS
  have hTCoordinate (j : Fin 2) :
      HasFDerivAt (fun z => t (chart.symm z) j) ((p j).comp dt) y :=
    (p j).hasFDerivAt.comp y hT
  have hSConj (j : Fin 2) :
      HasFDerivAt (fun z => star (s (chart.symm z) j))
        (Complex.conjCLE.toContinuousLinearMap.comp ((p j).comp ds)) y :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y (hSCoordinate j)
  have hSContinuous (j : Fin 2) : ContinuousAt (fun z => s z j) x :=
    (p j).continuous.continuousAt.comp hs.continuousAt
  have hTContinuous (j : Fin 2) : ContinuousAt (fun z => t z j) x :=
    (p j).continuous.continuousAt.comp ht.continuousAt
  have hDetContinuous : ContinuousAt (fun z => detPair (s z) (t z)) x :=
    ((hSContinuous 0).mul (hTContinuous 1)).sub ((hSContinuous 1).mul (hTContinuous 0))
  have chartBack : chart.symm y = x := extChartAt_to_inv x
  constructor
  · have hF := ((hSConj 0).mul (hTCoordinate 0)).add ((hSConj 1).mul (hTCoordinate 1))
    have hEq :
        (fun z : Model => star (s (chart.symm z) 0) * t (chart.symm z) 0 +
          star (s (chart.symm z) 1) * t (chart.symm z) 1) =
          (fun z => inner ℂ (s z) (t z)) ∘ chart.symm := by
      funext z
      exact (innerTwo _ _).symm
    change HasFDerivAt (fun z : Model => star (s (chart.symm z) 0) * t (chart.symm z) 0 +
      star (s (chart.symm z) 1) * t (chart.symm z) 1) _ y at hF
    rw [hEq] at hF
    have hM := (derivativeInChart x).mpr ⟨hs.continuousAt.inner ht.continuousAt, hF⟩
    have hOriginal := hM.congr_of_eventuallyEq_abuse hg
    change (mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, ℂ) g x) v = inner ℂ (ds v) (t x) + inner ℂ (s x) (dt v)
    rw [hOriginal.mfderiv]
    change (star (s (chart.symm y) 0) * dt v 0 + t (chart.symm y) 0 * star (ds v 0)) +
      (star (s (chart.symm y) 1) * dt v 1 + t (chart.symm y) 1 * star (ds v 1)) = _
    simp only [chartBack, innerTwo]
    ring
  · have hF := ((hSCoordinate 0).mul (hTCoordinate 1)).sub
      ((hSCoordinate 1).mul (hTCoordinate 0))
    change HasFDerivAt ((fun z => detPair (s z) (t z)) ∘ chart.symm) _ y at hF
    have hM := (derivativeInChart x).mpr ⟨hDetContinuous, hF⟩
    have hOriginal := hM.congr_of_eventuallyEq_abuse hk
    change (mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, ℂ) k x) v = detPair (ds v) (t x) + detPair (s x) (dt v)
    rw [hOriginal.mfderiv]
    change (s (chart.symm y) 0 * dt v 1 + t (chart.symm y) 1 * ds v 0) -
      (s (chart.symm y) 1 * dt v 0 + t (chart.symm y) 0 * ds v 1) = _
    simp only [chartBack, detPair]
    ring

run_cmd recordBoundary "REAL_CHART_PRODUCT_AND_DETERMINANT_DERIVATIVES"

set_option linter.unusedTactic false in
theorem same_fundamental_connection_preserves_hermitian_and_determinant :
  let E := EuclideanSpace ℝ (Fin 4);
  let I := 𝓘(ℝ, E);
  let F := EuclideanSpace ℂ (Fin 2);
  let M := Matrix (Fin 2) (Fin 2) ℂ;
  ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
    (ι : Type v) (Z : VectorBundleCore ℝ X F ι) (sm : Z.IsContMDiff I ∞)
    (h : ι → ι → X → M)
    (a : ι → Fin 2 → Fin 2 → (x : X) → TangentSpace I x →L[ℝ] ℂ),
    letI : Z.IsContMDiff I ∞ := sm;
    letI : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
      fun _ => inferInstanceAs (NormedAddCommGroup F);
    letI : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
      fun _ => inferInstanceAs (NormedSpace ℝ F);
    letI : ∀ x : X, NormedSpace ℂ (Z.Fiber x) :=
      fun _ => inferInstanceAs (NormedSpace ℂ F);
    letI : ∀ x : X, InnerProductSpace ℂ (Z.Fiber x) :=
      fun _ => inferInstanceAs (InnerProductSpace ℂ F);
    let form := fun (i : ι) (x : X) (v : TangentSpace I x) =>
      Matrix.of (fun j k : Fin 2 => a i j k x v);
    let coord := fun (i : ι) (σ : (x : X) → Z.Fiber x) (x : X) =>
      ((Z.localTriv i) (⟨x, σ x⟩ : Z.TotalSpace)).2;
    ∀ (Δ : F [⋀^Fin 2]→L[ℂ] ℂ) (A : CovariantDerivative I F Z.Fiber),
      (∀ i j x (v : F), Z.coordChange i j x v = Matrix.toEuclideanLin (h j i x) v) →
      (∀ (i : ι) (σ : (x : X) → Z.Fiber x) (x : X), x ∈ Z.baseSet i →
        MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y : X => (⟨y, σ y⟩ : Z.TotalSpace)) x →
        ∀ v : TangentSpace I x,
          ((Z.localTriv i) (⟨x, A σ x v⟩ : Z.TotalSpace)).2 =
            (show F from mfderiv I 𝓘(ℝ, F) (coord i σ) x v) +
            Matrix.toEuclideanLin (form i x v) (coord i σ x)) →
      (∀ v w : F, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) →
      (∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j →
        h i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ (i : ι) (x : X), x ∈ Z.baseSet i → ∀ u : TangentSpace I x,
        (form i x u).conjTranspose + form i x u = 0 ∧ Matrix.trace (form i x u) = 0) →
      ∀ (σ τ : (x : X) → Z.Fiber x) (x : X),
        MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y : X => (⟨y, σ y⟩ : Z.TotalSpace)) x →
        MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y : X => (⟨y, τ y⟩ : Z.TotalSpace)) x →
        ∀ u : TangentSpace I x,
          (mvfderiv I (fun y => inner ℂ (σ y) (τ y)) x u =
            inner ℂ (A σ x u) (τ x) + inner ℂ (σ x) (A τ x u)) ∧
          (mvfderiv I (fun y => Δ ![(show F from σ y), (show F from τ y)]) x u =
            Δ ![(show F from A σ x u), (show F from τ x)] +
            Δ ![(show F from σ x), (show F from A τ x u)]) := by
  intro E I F M X instX instChart instMan ι Z sm h a
  let _ : Z.IsContMDiff I ∞ := sm
  let _ : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F)
  let _ : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F)
  let _ : ∀ x : X, NormedSpace ℂ (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℂ F)
  let _ : ∀ x : X, InnerProductSpace ℂ (Z.Fiber x) :=
    fun _ => inferInstanceAs (InnerProductSpace ℂ F)
  dsimp only
  intro Δ A hTransition hConnection hDelta hSU hLie σ τ x hσ hτ u
  let i := Z.indexAt x
  have hx : x ∈ Z.baseSet i := Z.mem_baseSet_at x
  let _ : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  let read (y : X) (w : Z.Fiber y) : F :=
    ((Z.localTriv i) (⟨y,w⟩ : Z.TotalSpace)).2
  let s (y : X) : F := read y (σ y)
  let t (y : X) : F := read y (τ y)
  have hs : MDifferentiableAt I 𝓘(ℝ, F) s x :=
    ((Z.localTriv i).mdifferentiableAt_section_iff I σ hx).mp hσ
  have ht : MDifferentiableAt I 𝓘(ℝ, F) t x :=
    ((Z.localTriv i).mdifferentiableAt_section_iff I τ hx).mp hτ
  have readValue (y : X) (w : Z.Fiber y) :
      read y w = Matrix.toEuclideanLin (h i (Z.indexAt y) y) w := by
    change ((Z.localTriv i) (⟨y,w⟩ : Z.TotalSpace)).2 = _
    rw [VectorBundleCore.localTriv_apply]
    exact hTransition (Z.indexAt y) i y w
  have readInner (y : X) (hy : y ∈ Z.baseSet i) (v w : Z.Fiber y) :
      inner ℂ (read y v) (read y w) = inner ℂ v w := by
    rw [readValue y v, readValue y w]
    exact unitaryInner _ (Matrix.mem_specialUnitaryGroup_iff.mp
      (hSU i (Z.indexAt y) y hy (Z.mem_baseSet_at y))).1 v w
  have readDet (y : X) (hy : y ∈ Z.baseSet i) (v w : Z.Fiber y) :
      detPair (read y v) (read y w) = Δ ![(show F from v),(show F from w)] := by
    rw [readValue y v, readValue y w, hDelta]
    exact unitDet _ (Matrix.mem_specialUnitaryGroup_iff.mp
      (hSU i (Z.indexAt y) y hy (Z.mem_baseSet_at y))).2 v w
  have eInner : (fun y => inner ℂ (σ y) (τ y)) =ᶠ[𝓝 x]
      fun y => inner ℂ (s y) (t y) := by
    filter_upwards [(Z.isOpen_baseSet i).mem_nhds hx] with y hy
    exact (readInner y hy (σ y) (τ y)).symm
  have eDet : (fun y => Δ ![(show F from σ y),(show F from τ y)]) =ᶠ[𝓝 x]
      fun y => detPair (s y) (t y) := by
    filter_upwards [(Z.isOpen_baseSet i).mem_nhds hx] with y hy
    exact (readDet y hy (σ y) (τ y)).symm
  run_tac do
    liftM (recordBoundary "SAME_SU2_GERMS")
  obtain ⟨hInnerDeriv, hDetDeriv⟩ := chartPairDerivative s t x hs ht _ _ eInner eDet u
  let ds : F := mfderiv I 𝓘(ℝ, F) s x u
  let dt : F := mfderiv I 𝓘(ℝ, F) t x u
  let C : M := Matrix.of (fun j k => a i j k x u)
  have hAσ : read x (A σ x u) = ds + action C (s x) := hConnection i σ x hx hσ u
  have hAτ : read x (A τ x u) = dt + action C (t x) := hConnection i τ x hx hτ u
  obtain ⟨hSkew, hTrace⟩ := hLie i x hx u
  constructor
  · calc
      _ = inner ℂ ds (t x) + inner ℂ (s x) dt := hInnerDeriv
      _ = inner ℂ (read x (A σ x u)) (t x) + inner ℂ (s x) (read x (A τ x u)) := by
        rw [hAσ, hAτ]
        exact (skewInner C hSkew (s x) (t x) ds dt).symm
      _ = _ := by
        change inner ℂ (read x (A σ x u)) (read x (τ x)) +
          inner ℂ (read x (σ x)) (read x (A τ x u)) = _
        rw [readInner x hx, readInner x hx]
        rfl
  · calc
      _ = detPair ds (t x) + detPair (s x) dt := hDetDeriv
      _ = detPair (read x (A σ x u)) (t x) + detPair (s x) (read x (A τ x u)) := by
        rw [hAσ, hAτ]
        exact (traceZeroDet C hTrace (s x) (t x) ds dt).symm
      _ = _ := by
        change detPair (read x (A σ x u)) (read x (τ x)) +
          detPair (read x (σ x)) (read x (A τ x u)) = _
        rw [readDet x hx, readDet x hx]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalConnectionPreservesSU2
