import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndHasItsActualUnitParallelTimeDirection
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDParallelTimeFunctionIsSmoothAcrossTheActualFullAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedEndCutoffHasItsCovariantTimeCommutator

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1221:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev V4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev axis (i : Fin 4) : V4 := EuclideanSpace.single i 1
private abbrev Metric := SmoothMetric (n := 4) V4
private abbrev pairing := originalCoverMetricLinear
private abbrev christoffel := originalCoverChristoffelLinear

open Lean in
local macro "native_koszul" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDProductEndTimeHasParallelDifferentialInTheSameCover
  return mkIdent ((Name.mkNum (`_private ++ mod) 0).append (mod ++ `flatMetric_koszul))

open Lean in
local macro "native_metric_nonzero" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndHasItsActualUnitParallelTimeDirection
  return mkIdent ((Name.mkNum (`_private ++ mod) 0).append (mod ++ `metric_nonzero))

open Lean in
local macro "native_coordinate_sum" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
  return mkIdent ((Name.mkNum (`_private ++ mod) 0).append (mod ++ `coordinate_sum))

open Lean in
local macro "native_collect_terms" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
  return mkIdent ((Name.mkNum (`_private ++ mod) 0).append (mod ++ `collect_cover_terms))

private theorem pair_symm (m : Metric) (x a b : V4) :
    pairing m x a b = pairing m x b a :=
  m.symmetric x _ _

private theorem coordinate_sum (v : V4) : (∑ i, v.ofLp i • axis i) = v :=
  native_coordinate_sum v

private theorem same_christoffel_on (g0 g1 : Metric) (U : Set V4) (hU : IsOpen U)
    (hMetric : ∀ a b, Set.EqOn (fun x => pairing g0 x a b) (fun x => pairing g1 x a b) U)
    (x : V4) (hx : x ∈ U) (v w : V4) :
    christoffel g0 x v w = christoffel g1 x v w := by
  have hderiv (a b c : V4) :
      fderiv ℝ (fun y => pairing g0 y a b) x c =
        fderiv ℝ (fun y => pairing g1 y a b) x c :=
    DFunLike.congr_fun ((hMetric a b).eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq c
  have hKos (g : Metric) (z : V4) :
      2 * pairing g x (christoffel g x v w) z =
        fderiv ℝ (fun y => pairing g y w z) x v +
          fderiv ℝ (fun y => pairing g y z v) x w -
          fderiv ℝ (fun y => pairing g y v w) x z :=
    native_koszul g x v w z
  have hEach (z : V4) : pairing g0 x (christoffel g0 x v w - christoffel g1 x v w) z = 0 := by
    have h0 := hKos g0 z
    have h1 := hKos g1 z
    rw [hderiv w z v, hderiv z v w, hderiv v w z] at h0
    have he : pairing g0 x (christoffel g1 x v w) z = pairing g1 x (christoffel g1 x v w) z :=
      hMetric (christoffel g1 x v w) z hx
    rw [map_sub, sub_apply, he]
    linarith
  exact sub_eq_zero.mp (native_metric_nonzero g0 x _ (hEach _))

private def gram (g : Metric) (x : V4) : M4 :=
  fun i j => pairing g x (axis i) (axis j)

private def invGram (g : Metric) (x : V4) : M4 :=
  @Inv.inv M4 Matrix.inv (gram g x)

private theorem invGram_symm (g : Metric) (x : V4) (i j : Fin 4) :
    invGram g x i j = invGram g x j i := by
  have hs : (gram g x).transpose = gram g x := by
    ext a b
    exact pair_symm g x (axis b) (axis a)
  have ht : (invGram g x).transpose = invGram g x := by
    unfold invGram
    rw [Matrix.transpose_nonsing_inv, hs]
  exact (congrFun (congrFun ht j) i)

private theorem dual_coordinates (g : Metric) (x t : V4) (dt : V4 →L[ℝ] ℝ)
    (hp : (gram g x).PosDef) (hd : ∀ v, pairing g x t v = dt v) :
    t.ofLp = (invGram g x).mulVec (fun i => dt (axis i)) := by
  let G := gram g x
  let Q := invGram g x
  let coords : Fin 4 → ℝ := fun i => dt (axis i)
  have hEq : G.mulVec t.ofLp = coords := by
    funext i
    calc
      G.mulVec t.ofLp i = pairing g x (axis i) t := by
        have hs := congrArg (pairing g x (axis i)) (coordinate_sum t)
        simpa only [gram, G, Matrix.mulVec, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm] using hs
      _ = pairing g x t (axis i) := pair_symm g x _ _
      _ = coords i := hd _
  have hUnit : IsUnit G.det := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  calc
    t.ofLp = Q.mulVec (G.mulVec t.ofLp) := by
      rw [Matrix.mulVec_mulVec]
      change t.ofLp = ((@Inv.inv M4 Matrix.inv G) * G).mulVec t.ofLp
      rw [Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mulVec]
    _ = Q.mulVec coords := congrArg Q.mulVec hEq

private def traceWith (q : M4) (v : Fin 4 → Fin 4 → Ad) : Ad :=
  ∑ i, ∑ j, q i j • v i j

private theorem trace_add (q : M4) (a b : Fin 4 → Fin 4 → Ad) :
    traceWith q (fun i j => a i j + b i j) = traceWith q a + traceWith q b := by
  simp only [traceWith, smul_add, Finset.sum_add_distrib]

private theorem trace_smul (q : M4) (c : ℝ) (a : Fin 4 → Fin 4 → Ad) :
    traceWith q (fun i j => c • a i j) = c • traceWith q a := by
  simp only [traceWith, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => t • a i j) (mul_comm _ _)

private theorem trace_transpose (q : M4) (hs : ∀ i j, q i j = q j i)
    (a : Fin 4 → Fin 4 → Ad) :
    traceWith q (fun i j => a j i) = traceWith q a := by
  unfold traceWith
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg (fun c : ℝ => c • a i j) (hs j i)

private theorem contract_vector (g : Metric) (x t : V4) (dt : V4 →L[ℝ] ℝ)
    (hp : (gram g x).PosDef) (hd : ∀ v, pairing g x t v = dt v) (L : V4 →L[ℝ] Ad) :
    traceWith (invGram g x) (fun i j => (dt (axis j)) • L (axis i)) = L t := by
  have ht := dual_coordinates g x t dt hp hd
  calc
    _ = ∑ i, (∑ j, invGram g x i j * dt (axis j)) • L (axis i) := by
      simp only [traceWith, Finset.sum_smul, smul_smul]
    _ = ∑ i, t.ofLp i • L (axis i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [congrFun ht i]
      rfl
    _ = L (∑ i, t.ofLp i • axis i) := by simp only [map_sum, map_smul]
    _ = L t := congrArg L (coordinate_sum t)

private theorem differentiable_on_open {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : V4 → A} {O : Set V4} (hO : IsOpen O) {x : V4} (hx : x ∈ O)
    (h : ContDiffOn ℝ ∞ f O) : DifferentiableAt ℝ f x :=
  ((h x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)

private def firstJet {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : V4 → A) (x : V4) (i : Fin 4) : A :=
  fderiv ℝ f x (axis i)

private def secondJet {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : V4 → A) (x : V4) (i j : Fin 4) : A :=
  fderiv ℝ (fun y => firstJet f y j) x (axis i)

private theorem firstJet_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : V4 → A} {O : Set V4} (hO : IsOpen O) (h : ContDiffOn ℝ ∞ f O) (j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => firstJet f y j) O :=
  (h.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

private theorem product_jets {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {O : Set V4} (hO : IsOpen O)
    (c : V4 → ℝ) (f : V4 → A) (hc : ContDiffOn ℝ ∞ c O) (hf : ContDiffOn ℝ ∞ f O)
    (x : V4) (hx : x ∈ O) :
    (∀ i, firstJet (fun y => c y • f y) x i =
      c x • firstJet f x i + firstJet c x i • f x) ∧
    ∀ i j, secondJet (fun y => c y • f y) x i j =
      c x • secondJet f x i j + firstJet c x i • firstJet f x j +
        firstJet c x j • firstJet f x i + secondJet c x i j • f x := by
  have hFirst (y : V4) (hy : y ∈ O) (j : Fin 4) :
      firstJet (fun z => c z • f z) y j = c y • firstJet f y j + firstJet c y j • f y := by
    have h := fderiv_smul (differentiable_on_open hO hy hc) (differentiable_on_open hO hy hf)
    exact DFunLike.congr_fun h (axis j)
  refine ⟨hFirst x hx,?_⟩
  intro i j
  have hGerm : (fun y => firstJet (fun z => c z • f z) y j) =ᶠ[𝓝 x]
      (fun y => c y • firstJet f y j + firstJet c y j • f y) := by
    filter_upwards [hO.mem_nhds hx] with y hy using hFirst y hy j
  have hC := (differentiable_on_open hO hx hc).hasFDerivAt
  have hF := (differentiable_on_open hO hx hf).hasFDerivAt
  have hDc := (differentiable_on_open hO hx (firstJet_smooth hO hc j)).hasFDerivAt
  have hDf := (differentiable_on_open hO hx (firstJet_smooth hO hf j)).hasFDerivAt
  have hProd := ((hC.smul hDf).add (hDc.smul hF)).fderiv
  calc
    _ = fderiv ℝ (fun y => c y • firstJet f y j + firstJet c y j • f y) x (axis i) :=
      DFunLike.congr_fun hGerm.fderiv_eq _
    _ = _ := by
      have hEval : fderiv ℝ (fun y => c y • firstJet f y j + firstJet c y j • f y) x (axis i) =
          (c x • secondJet f x i j + firstJet c x i • firstJet f x j) +
            (firstJet c x j • firstJet f x i + secondJet c x i j • f x) := by
        have hPi : (fun y => c y • firstJet f y j + firstJet c y j • f y) =
            c • (fun y => firstJet f y j) + (fun y => firstJet c y j) • f := by
          funext y
          rfl
        rw [hPi]
        simpa only [firstJet, secondJet, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using
          DFunLike.congr_fun hProd (axis i)
      rw [hEval]
      abel

private theorem profile_jets {O : Set V4} (hO : IsOpen O)
    (time : V4 → ℝ) (φ : ℝ → ℝ) (ht : ContDiffOn ℝ ∞ time O)
    (hφ : ContDiff ℝ ∞ φ) (x : V4) (hx : x ∈ O) :
    (∀ i, firstJet (φ ∘ time) x i = deriv φ (time x) * firstJet time x i) ∧
    ∀ i j, secondJet (φ ∘ time) x i j =
      deriv (deriv φ) (time x) * firstJet time x i * firstJet time x j +
        deriv φ (time x) * secondJet time x i j := by
  have hComp (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ) (y : V4) (hy : y ∈ O) (j : Fin 4) :
      firstJet (ψ ∘ time) y j = deriv ψ (time y) * firstJet time y j := by
    exact DFunLike.congr_fun ((hψ (time y)).hasDerivAt.comp_hasFDerivAt y
      (differentiable_on_open hO hy ht).hasFDerivAt).fderiv (axis j)
  refine ⟨hComp φ (hφ.differentiable (by simp)) x hx,?_⟩
  intro i j
  have hGerm : (fun y => firstJet (φ ∘ time) y j) =ᶠ[𝓝 x]
      (fun y => deriv φ (time y) * firstJet time y j) := by
    filter_upwards [hO.mem_nhds hx] with y hy using hComp φ (hφ.differentiable (by simp)) y hy j
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have ha := differentiable_on_open hO hx (hφ'.comp_contDiffOn ht)
  have hb := differentiable_on_open hO hx (firstJet_smooth hO ht j)
  calc
    _ = fderiv ℝ (fun y => deriv φ (time y) * firstJet time y j) x (axis i) :=
      DFunLike.congr_fun hGerm.fderiv_eq _
    _ = _ := by
      have he : fderiv ℝ (fun y => deriv φ (time y) * firstJet time y j) x (axis i) =
          deriv φ (time x) * secondJet time x i j +
            firstJet time x j * firstJet (deriv φ ∘ time) x i := by
        have hPi : (fun y => deriv φ (time y) * firstJet time y j) =
            (deriv φ ∘ time) * (fun y => firstJet time y j) := by
          funext y
          rfl
        rw [hPi]
        simpa only [firstJet, secondJet, Function.comp_apply, add_apply, smul_apply, smul_eq_mul] using
          DFunLike.congr_fun (fderiv_mul ha hb) (axis i)
      rw [he, hComp (deriv φ) (hφ'.differentiable (by simp)) x hx i]
      ring

private def firstCoefficient (q : M4) (b : Fin 4 → EndAd) (Γ : Fin 4 → Fin 4 → V4)
    (k : Fin 4) : EndAd :=
  -∑ i, ∑ j, q i j • (((if j = k then b i else 0) + (if i = k then b j else 0)) -
    (Γ i j).ofLp k • ContinuousLinearMap.id ℝ Ad)

private abbrev weightedJet (b : Fin 4 → EndAd) (Γ : Fin 4 → Fin 4 → V4)
    (f : V4 → Ad) (x : V4) (i j : Fin 4) : Ad :=
  secondJet f x i j + b i (firstJet f x j) + b j (firstJet f x i) -
    fderiv ℝ f x (Γ i j)

private theorem operator_regroup (q : M4) (b : Fin 4 → EndAd) (Γ : Fin 4 → Fin 4 → V4)
    (f : V4 → Ad) (x : V4) (z : EndAd) :
    -(traceWith q (secondJet f x)) +
      (∑ i, firstCoefficient q b Γ i (firstJet f x i)) + z (f x) =
    -(traceWith q (weightedJet b Γ f x)) + z (f x) := by
  have hDirectional (v : V4) : (∑ k, v.ofLp k • firstJet f x k) = fderiv ℝ f x v := by
    have h := congrArg (fderiv ℝ f x) (coordinate_sum v)
    simpa only [firstJet, map_sum, map_smul] using h
  have h := native_collect_terms q (fun i j k => (Γ i j).ofLp k) b (fun _ _ => 0)
    (firstJet f x) (secondJet f x) (f x)
  simp only [zero_apply, add_zero, smul_zero, Finset.sum_const_zero, neg_zero, hDirectional] at h
  exact congrArg (fun a : Ad => a + z (f x)) h.symm

private def weightConnectionAt (B : V4 →L[ℝ] EndAd) (a : ℝ) (dw : V4 →L[ℝ] ℝ) :
    V4 →L[ℝ] EndAd :=
  B + (a • dw).smulRight (ContinuousLinearMap.id ℝ Ad)

private theorem weightConnection_apply (B : V4 →L[ℝ] EndAd) (a : ℝ)
    (dw : V4 →L[ℝ] ℝ) (v : V4) :
    weightConnectionAt B a dw v = B v + (a * dw v) • ContinuousLinearMap.id ℝ Ad := by
  simp only [weightConnectionAt, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

private def operatorAt (g : Metric) (x : V4) (b : Fin 4 → EndAd) (z : EndAd)
    (f : V4 → Ad) : Ad :=
  -(traceWith (invGram g x) (secondJet f x)) +
    (∑ i, firstCoefficient (invGram g x) b (fun i j => christoffel g x (axis i) (axis j))
      i (firstJet f x i)) + z (f x)

set_option maxHeartbeats 3500000 in
private theorem pointwise_time_commutator (g : Metric) (O : Set V4) (hO : IsOpen O)
    (time : V4 → ℝ) (ht : ContDiffOn ℝ ∞ time O)
    (T : V4 → V4) (x : V4) (hx : x ∈ O)
    (hH : ∀ v w : V4, (fderiv ℝ (fderiv ℝ time) x) v w =
      fderiv ℝ time x (christoffel g x v w))
    (hp : (gram g x).PosDef)
    (hd : ∀ v, pairing g x (T x) v = fderiv ℝ time x v)
    (hUnit : fderiv ℝ time x (T x) = 1)
    (B : V4 →L[ℝ] EndAd) (a : ℝ) (dw : V4 →L[ℝ] ℝ) (z : EndAd)
    (φ : ℝ → ℝ) (f : V4 → Ad) (hφ : ContDiff ℝ ∞ φ) (hf : ContDiffOn ℝ ∞ f O) :
    let b := fun i => weightConnectionAt B a dw (axis i);
    operatorAt g x b z (fun y => φ (time y) • f y) - φ (time x) • operatorAt g x b z f =
      -(deriv (deriv φ) (time x) • f x) -
        (2 * deriv φ (time x)) •
          (fderiv ℝ f x (T x) + B (T x) (f x) + (a * dw (T x)) • f x) := by
  intro b
  let c := φ ∘ time
  let ft : V4 → Ad := fun y => c y • f y
  let q := invGram g x
  let Γ : Fin 4 → Fin 4 → V4 := fun i j => christoffel g x (axis i) (axis j)
  let dt := fderiv ℝ time x
  let d1 := deriv φ (time x)
  let d2 := deriv (deriv φ) (time x)
  let L : V4 →L[ℝ] Ad := fderiv ℝ f x + (weightConnectionAt B a dw).flip (f x)
  let H : V4 →L[ℝ] Ad := dt.smulRight (f x)
  have hCf : ContDiffOn ℝ ∞ c O := hφ.comp_contDiffOn ht
  obtain ⟨hFirst,hSecond⟩ := product_jets hO c f hCf hf x hx
  obtain ⟨hcFirst,hcSecond⟩ := profile_jets hO time φ ht hφ x hx
  have hC : fderiv ℝ c x = d1 • dt :=
    ((hφ.differentiable (by simp) (time x)).hasDerivAt.comp_hasFDerivAt x
      (differentiable_on_open hO hx ht).hasFDerivAt).fderiv
  have hFprod (v : V4) :
      fderiv ℝ ft x v = c x • fderiv ℝ f x v + (d1 * dt v) • f x := by
    have hh := fderiv_smul (differentiable_on_open hO hx hCf) (differentiable_on_open hO hx hf)
    change fderiv ℝ (c • f) x v = _
    have hEval := DFunLike.congr_fun hh v
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hC, smul_eq_mul] using hEval
  have hdtSmooth : ContDiffOn ℝ ∞ (fderiv ℝ time) O := ht.fderiv_of_isOpen hO (by simp)
  have hTsecond (i j : Fin 4) : secondJet time x i j = dt (Γ i j) := by
    change fderiv ℝ (fun y => fderiv ℝ time y (axis j)) x (axis i) = _
    rw [fderiv_clm_apply (differentiable_on_open hO hx hdtSmooth) (differentiableAt_const (axis j))]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    exact hH (axis i) (axis j)
  have hL (i : Fin 4) : L (axis i) = firstJet f x i + b i (f x) := rfl
  have hFT1 (i : Fin 4) : firstJet ft x i =
      c x • firstJet f x i + (d1 * dt (axis i)) • f x := by
    have hi : firstJet c x i = d1 * dt (axis i) := hcFirst i
    have hj : firstJet ft x i = c x • firstJet f x i + firstJet c x i • f x := hFirst i
    rw [hj, hi]
  have hFT2 (i j : Fin 4) : secondJet ft x i j =
      c x • secondJet f x i j + (d1 * dt (axis i)) • firstJet f x j +
        (d1 * dt (axis j)) • firstJet f x i +
        (d2 * dt (axis i) * dt (axis j) + d1 * dt (Γ i j)) • f x := by
    have hi (k : Fin 4) : firstJet c x k = d1 * dt (axis k) := hcFirst k
    have hij : secondJet c x i j = d2 * dt (axis i) * dt (axis j) +
        d1 * secondJet time x i j := hcSecond i j
    have hj : secondJet ft x i j = c x • secondJet f x i j +
        firstJet c x i • firstJet f x j + firstJet c x j • firstJet f x i +
        secondJet c x i j • f x := hSecond i j
    rw [hj, hi i, hi j, hij, hTsecond i j]
  have hA (i j : Fin 4) :
      weightedJet b Γ ft x i j =
        c x • weightedJet b Γ f x i j +
          d2 • (dt (axis j) • H (axis i)) +
          d1 • (dt (axis j) • L (axis i) + dt (axis i) • L (axis j)) := by
    simp only [weightedJet, hFT2 i j, hFT1 i, hFT1 j, hFprod (Γ i j), hL,
      map_add, map_smul, H, ContinuousLinearMap.smulRight_apply]
    first | module
  have hTrace :
      traceWith q (weightedJet b Γ ft x) =
        c x • traceWith q (weightedJet b Γ f x) + d2 • f x + (2 * d1) • L (T x) := by
    have hRight := contract_vector g x (T x) dt hp hd L
    have hLeft : traceWith q (fun i j => dt (axis i) • L (axis j)) = L (T x) :=
      (trace_transpose q (invGram_symm g x) (fun i j => dt (axis j) • L (axis i))).trans hRight
    have hPure : traceWith q (fun i j => dt (axis j) • H (axis i)) = f x := by
      have hUnit' : dt (T x) = 1 := hUnit
      simpa only [H, ContinuousLinearMap.smulRight_apply, hUnit', one_smul] using
        contract_vector g x (T x) dt hp hd H
    have hCon := congrArg (traceWith q) (funext fun i => funext fun j => hA i j)
    rw [trace_add, trace_add, trace_smul, trace_smul, trace_smul, trace_add, hPure, hRight, hLeft] at hCon
    rw [hCon]
    first | module
  have hOp (r : V4 → Ad) :
      operatorAt g x b z r = -(traceWith q (weightedJet b Γ r x)) + z (r x) :=
    operator_regroup q b Γ r x z
  have hLValue : L (T x) =
      fderiv ℝ f x (T x) + B (T x) (f x) + (a * dw (T x)) • f x := by
    simp only [L, add_apply, ContinuousLinearMap.flip_apply, weightConnection_apply, smul_apply,
      ContinuousLinearMap.id_apply, add_assoc]
  change operatorAt g x b z ft - c x • operatorAt g x b z f =
    -(d2 • f x) - (2 * d1) • (fderiv ℝ f x (T x) + B (T x) (f x) + (a * dw (T x)) • f x)
  rw [hOp, hOp, hTrace, ← hLValue]
  change (-(c x • traceWith q (weightedJet b Γ f x) + d2 • f x + (2 * d1) • L (T x)) +
    z (c x • f x)) - c x • (-(traceWith q (weightedJet b Γ f x)) + z (f x)) = _
  rw [map_smul]
  first | module

run_cmd recordBoundary "SAME_COVARIANT_TIME_CONTRACTION"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem actual_weight_normalized_end_operator_has_its_literal_time_cutoff_commutator :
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  ∀ (s : Completion.Surface disk) (endSide : Bool),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let V := Model 4;
    let F := ASDGeometry.uniformizingMap G ν C.chart;
    let em := ASDGeometry.openEndMap (d := disk) endSide;
    let O := U ∩ F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
    let time := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk ∘ F;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
      ASDAdjoint.coverPoint ν C.chart z;
    let EndA := ad →L[ℝ] ad;
    ∀ (w : Model 4 → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) →
    ∃ (gc : SmoothMetric (n := 4) (Model 4))
        (B : Model 4 → Model 4 →L[ℝ] ad →L[ℝ] ad),
      ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : Model 4,
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z u)
          (ASDAdjoint.coverTangent ν C.chart z v)) ∧
      let gram := fun x : Model 4 => (fun i j : Fin 4 =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Matrix (Fin 4) (Fin 4) ℝ);
      let Γ := fun (i j k : Fin 4) (x : Model 4) =>
        (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
      let I := ContinuousLinearMap.id ℝ ad;
      let Bφ := fun (i : Fin 4) (x : Model 4) =>
        B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
      let lower := fun (k : Fin 4) (x : Model 4) =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I) : EndA);
      let zero := fun x : Model 4 =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
            ∑ k : Fin 4, (Γ i j k x) • Bφ k x) : EndA);
      ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U,Matrix.PosDef (gram x)) ∧
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      ∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : Model 4 → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          θ z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          C.fiberIsometry z (((S.weight (pc z))⁻¹) •
              scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) =
            -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z.val)) i j) •
                fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z.val (dir i)) +
            (∑ i : Fin 4, lower i z.val (fderiv ℝ θ z.val (dir i))) + zero z.val (θ z.val) ∧
      let m := fun (x u v : V) =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
      let gi := fun x => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x);
      let N := fun (f : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, gi x i j •
          fderiv ℝ (fun z => fderiv ℝ f z (dir j)) x (dir i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ f x (dir i))) + zero x (f x);
      IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
      (∀ x ∈ O, ∀ u v : V,
        (fderiv ℝ (fderiv ℝ time) x) u v =
          fderiv ℝ time x (originalCoverChristoffelLinear gc x u v)) ∧
      ∃ T : V → V,
        ContDiffOn ℝ ∞ T O ∧
        (∀ x ∈ O, ∀ v, m x (T x) v = fderiv ℝ time x v) ∧
        (∀ x ∈ O, m x (T x) (T x) = 1 ∧ fderiv ℝ time x (T x) = 1) ∧
        (∀ x ∈ O, ∀ v, fderiv ℝ T x v + originalCoverChristoffelLinear gc x v (T x) = 0) ∧
        (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ O →
          ∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val → em p = F z.val →
            ∀ hp : em p ∉ Set.range (Completion.surfaceMap disk),
              ∃ h : ASDGeometry.endPoint G endSide p hp = ASDAdjoint.coverPoint ν C.chart z,
                Eq.mp (congrArg (fun q : P => TangentSpace (𝓡 4) q) h)
                  (ASDGeometry.endVector G endSide p hp (0,1)) =
                  ASDAdjoint.coverTangent ν C.chart z (T z.val)) ∧
        let covTime := fun (f : V → ad) (x : V) =>
          fderiv ℝ f x (T x) + B x (T x) (f x) +
            ((w x)⁻¹ * fderiv ℝ w x (T x)) • f x;
        ∀ (φ : ℝ → ℝ) (f : V → ad),
          ContDiff ℝ ∞ φ → ContDiffOn ℝ ∞ f O →
          ∀ x ∈ O,
            N (fun y => φ (time y) • f y) x - φ (time x) • N f x =
              -(deriv (deriv φ) (time x) • f x) -
                (2 * deriv φ (time x)) • covTime f x := by
  classical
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
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hS hWeight s endSide C U V F em O time dir pc EndA w hw hwpos hwread
  obtain ⟨gc,B,hB,hPull,hCoeffs⟩ :=
    OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients.the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields
      S hS hWeight s w hw hwpos hwread
  obtain ⟨gEnd,hEnd⟩ :=
    OriginalASDFullAxisEndHasItsActualUnitParallelTimeDirection.the_same_original_outward_time_has_its_unit_parallel_full_axis_direction
      S hS s endSide
  obtain ⟨hPullEnd,hO,hTime,_,hHEnd,T,hTs,hDualEnd,hUnitEnd,hParallelEnd,hNativeT⟩ := hEnd
  let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  have hU : IsOpen U := C.uniformizing_open
  have hDense : U ⊆ closure Ω :=
    fun _ hx =>
      KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actual_full_source_subset_closure_off_axis
        ν C.chart hx
  have hM (a b : V) : Set.EqOn (fun x => pairing gc x a b) (fun x => pairing gEnd x a b) U := by
    apply Set.EqOn.of_subset_closure (s := Ω)
    · intro x hx
      let z : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨x,hx⟩
      exact (hPull z a b).trans (hPullEnd z a b).symm
    · exact (original_cover_metric_pairing_smooth gc a b).continuous.continuousOn
    · exact (original_cover_metric_pairing_smooth gEnd a b).continuous.continuousOn
    · exact fun _ hx => hx.1
    · exact hDense
  have hΓ x (hx : x ∈ O) (a b : V) :
      originalCoverChristoffelLinear gc x a b = originalCoverChristoffelLinear gEnd x a b :=
    same_christoffel_on gc gEnd U hU hM x hx.1 a b
  have hDual x (hx : x ∈ O) (a : V) :
      pairing gc x (T x) a = fderiv ℝ time x a :=
    (hM (T x) a hx.1).trans (hDualEnd x hx a)
  have hH x (hx : x ∈ O) (a b : V) :
      (fderiv ℝ (fderiv ℝ time) x) a b =
        fderiv ℝ time x (originalCoverChristoffelLinear gc x a b) := by
    rw [hΓ x hx a b]
    exact (hHEnd x hx a b).1
  have hParallel x (hx : x ∈ O) (a : V) :
      fderiv ℝ T x a + originalCoverChristoffelLinear gc x a (T x) = 0 := by
    rw [hΓ x hx a (T x)]
    exact hParallelEnd x hx a
  run_tac liftM (recordBoundary "SAME_PHYSICAL_METRIC_AND_UNIT_DIRECTION")
  obtain ⟨hGramS,hPos,hLower,hZero,hCore⟩ := hCoeffs
  refine ⟨gc,B,hB,hPull,?_⟩
  intro gramExact Γ I Bφ lower zero
  refine ⟨hGramS,hPos,hLower,hZero,?_⟩
  intro T0 θ hT0 hθ hθread z
  refine ⟨hCore T0 θ hT0 hθ hθread z,?_⟩
  intro m gi N
  refine ⟨hO,hTime,hH,T,hTs,hDual,?_,hParallel,hNativeT,?_⟩
  · intro x hx
    have hu := (hUnitEnd x hx).2
    exact ⟨(hDual x hx (T x)).trans hu,hu⟩
  intro covTime φ f hφ hf x hx
  run_tac liftM (recordBoundary "SAME_ACTUAL_PARENT_OPERATOR")
  have hMat : (gram gc x).PosDef := hPos x hx.1
  let b : Fin 4 → EndAd := fun i => weightConnectionAt (B x) (w x)⁻¹ (fderiv ℝ w x) (axis i)
  have hBφ : b = fun i => Bφ i x := by
    funext i
    exact weightConnection_apply (B x) (w x)⁻¹ (fderiv ℝ w x) (axis i)
  have hOperator (f' : V → ad) : N f' x = operatorAt gc x b (zero x) f' := by
    rw [hBφ]
    rfl
  rw [hOperator,hOperator]
  exact pointwise_time_commutator gc O hO time hTime T x hx (hH x hx) hMat (hDual x hx)
    (hUnitEnd x hx).2 (B x) (w x)⁻¹ (fderiv ℝ w x) (zero x) φ f hφ hf

run_cmd recordBoundary "SAME_ACTUAL_WEIGHTED_END_COMMUTATOR"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedEndCutoffHasItsCovariantTimeCommutator
