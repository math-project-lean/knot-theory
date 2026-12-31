import KnotHolonomy.ProofExecution20261113.S4ActualAxisGaugeCurvatureCommutesWithItsLift

noncomputable section
open Set Function Filter Manifold Module Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.S4ActualCyclicConnectionLawSuppliesAxisCurvature

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B744:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_65d490c8ed7c_B744_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B744" then
    IO.FS.withFile "B744_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private def reflected (c : Bool) (v : E4) : E4 := if c then reflection v else v

private theorem derivativeTail (c : Bool) (y v : E4) (i : Fin 4) :
    derivativeCandidate c y v i.succ = 2 * reflected c v i / denominator y -
      4 * inner ℝ y v * reflected c y i / denominator y ^ 2 := by
  cases c <;> rfl

private theorem reflectedAwayFirst (c : Bool) (v : E4) (i : Fin 4) (hi : i ≠ 0) :
    reflected c v i = v i := by
  cases c <;> simp [reflected, reflection, hi]

private theorem derivativeOnAxis (c : Bool) (y z : E4)
    (hy : y 2 = 0 ∧ y 3 = 0) (hz : z 2 = 0 ∧ z 3 = 0) :
    ambientDerivative c y z 3 = 0 ∧ ambientDerivative c y z 4 = 0 := by
  have h (i : Fin 4) (hi : i ≠ 0) (hyi : y i = 0) (hzi : z i = 0) :
      ambientDerivative c y z i.succ = 0 := by
    rw [(ambient_derivative c y).2 z, derivativeTail,
      reflectedAwayFirst c z i hi, reflectedAwayFirst c y i hi, hyi, hzi]
    simp
  exact ⟨h 2 (by decide) hy.1 hz.1, h 3 (by decide) hy.2 hz.2⟩

private theorem tangentLineEventually {O : Set E4} (ho : IsOpen O) {z : E4} (hz : z ∈ O)
    (ht : z 2 = 0 ∧ z 3 = 0) (j : Fin 4) (hj : j < 2) :
    ∀ᶠ t : ℝ in 𝓝 0, z + t • basis j ∈ O ∧
      (z + t • basis j) 2 = 0 ∧ (z + t • basis j) 3 = 0 := by
  have hBasis : basis j 2 = 0 ∧ basis j 3 = 0 := by
    fin_cases j <;> simp [basis] at hj ⊢
  have hCont : Continuous (fun t : ℝ => z + t • basis j) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hOpen : ∀ᶠ t : ℝ in 𝓝 0, z + t • basis j ∈ O :=
    hCont.continuousAt.eventually_mem (by simpa using ho.mem_nhds hz)
  filter_upwards [hOpen] with t hto
  refine ⟨hto, ?_, ?_⟩
  · change z 2 + t * basis j 2 = 0
    rw [ht.1, hBasis.1, mul_zero, add_zero]
  · change z 3 + t * basis j 3 = 0
    rw [ht.2, hBasis.2, mul_zero, add_zero]

private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev C2 := ASDSectors.SU2Model

private def affineLine (z w : E4) (t : ℝ) : E4 := z + t • w

private theorem affineLine_zero (z w : E4) : affineLine z w 0 = z := by
  simp [affineLine]

private theorem affineLine_tangent (z w : E4) :
    tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (affineLine z w)
      (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) = ⟨z, w⟩ := by
  let L : ℝ →L[ℝ] E4 := ContinuousLinearMap.toSpanSingleton ℝ w
  have hL : HasFDerivAt (affineLine z w) L (0 : ℝ) :=
    L.hasFDerivAt.const_add z
  have h : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (affineLine z w) 0 (1 : ℝ) : E4) = w := by
    rw [mfderiv_eq_fderiv, hL.fderiv]
    change (1 : ℝ) • w = w
    exact one_smul ℝ w
  exact Bundle.TotalSpace.ext (affineLine_zero z w) (heq_of_eq h)

private theorem affineLine_mdiff (z w : E4) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (affineLine z w) 0 :=
  ((ContinuousLinearMap.toSpanSingleton ℝ w).hasFDerivAt.const_add z).differentiableAt.mdifferentiableAt

private theorem tangentMap_germ {f g : ℝ → S4} (he : f =ᶠ[𝓝 0] g) :
    tangentMap 𝓘(ℝ, ℝ) (𝓡 4) f (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) =
      tangentMap 𝓘(ℝ, ℝ) (𝓡 4) g (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
  obtain ⟨U, hU, hOpen, h0⟩ := mem_nhds_iff.mp he
  have h := tangentMapWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 4)
    (s := U) (fun t ht => hU ht) (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) h0
  simpa only [tangentMapWithin, tangentMap, mfderivWithin_of_mem_nhds (hOpen.mem_nhds h0)] using h

private theorem qLine_tangent {q : E4 → S4} {z w : E4}
    (hq : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) q z) :
    tangentMap 𝓘(ℝ, ℝ) (𝓡 4) (q ∘ affineLine z w)
      (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) =
        ⟨q z, mfderiv 𝓘(ℝ, E4) (𝓡 4) q z w⟩ := by
  have hq0 : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) q (affineLine z w 0) := by
    rw [affineLine_zero]
    exact hq
  rw [tangentMap_comp_at (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) hq0 (affineLine_mdiff z w),
    affineLine_tangent]
  rfl

private theorem rotation_tangent {R : S4 → S4} {q : E4 → S4} {z w : E4}
    (hq : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) q z)
    (hR : MDifferentiableAt (𝓡 4) (𝓡 4) R (q z))
    (hFix : (R ∘ (q ∘ affineLine z w)) =ᶠ[𝓝 0] (q ∘ affineLine z w)) :
    (⟨R (q z), mfderiv (𝓡 4) (𝓡 4) R (q z) (mfderiv 𝓘(ℝ, E4) (𝓡 4) q z w)⟩ :
      TangentBundle (𝓡 4) S4) =
      ⟨q z, mfderiv 𝓘(ℝ, E4) (𝓡 4) q z w⟩ := by
  have hq0 : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) q (affineLine z w 0) := by
    rw [affineLine_zero]
    exact hq
  have hR0 : MDifferentiableAt (𝓡 4) (𝓡 4) R ((q ∘ affineLine z w) 0) := by
    simpa only [Function.comp_apply, affineLine_zero] using hR
  have h := tangentMap_germ hFix
  rw [tangentMap_comp_at (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) hR0
    (hq0.comp 0 (affineLine_mdiff z w)), qLine_tangent hq] at h
  exact h

private theorem projected_mfderiv {q : E4 → S4} {z : E4}
    (hq : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) q z) (w : E4) :
    S4NativeProjectedConnection.tangentProjection (q z)
      (fderiv ℝ (fun x : E4 => (q x : E5)) z w) =
      mfderiv 𝓘(ℝ, E4) (𝓡 4) q z w := by
  have hi : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) (q z) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have he := mvfderiv_comp_apply z hi hq w
  change mvfderiv 𝓘(ℝ, E4) (fun x : E4 => (q x : E5)) z w =
    S4OutwardNativeOrientation.ambientColumn (q z) (mfderiv 𝓘(ℝ, E4) (𝓡 4) q z w) at he
  rw [mvfderiv_eq_fderiv] at he
  exact (congrArg (S4NativeProjectedConnection.tangentProjection (q z)) he).trans
    (S4NativeProjectedConnection.projection_values.2 _ _)

private theorem lineDirectional {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E4 → Y} {z w : E4} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (f ∘ affineLine z w) 0 1 = fderiv ℝ f z w := by
  let L : ℝ →L[ℝ] E4 := ContinuousLinearMap.toSpanSingleton ℝ w
  have hL : HasFDerivAt (affineLine z w) L (0 : ℝ) := L.hasFDerivAt.const_add z
  have h : HasFDerivAt f (fderiv ℝ f z) (affineLine z w 0) := by
    rw [affineLine_zero]
    exact hf.hasFDerivAt
  exact (congrArg (fun A : ℝ →L[ℝ] Y => A 1) (h.comp (0 : ℝ) hL).fderiv).trans
    (by simp [L])

private theorem matrixDerivative {D : E4 → KMat} {z w : E4}
    (hD : DifferentiableAt ℝ D z) (u : C2) :
    fderiv ℝ (fun x => Matrix.toEuclideanLin (D x) u) z w =
      Matrix.toEuclideanLin (fderiv ℝ D z w) u := by
  let L : KMat →L[ℝ] C2 := (((((LinearMap.applyₗ (R := ℂ) (M := C2) (M₂ := C2) u) :
    (C2 →ₗ[ℂ] C2) →ₗ[ℂ] C2).comp
      (Matrix.toEuclideanLin : KMat ≃ₗ[ℂ] C2 →ₗ[ℂ] C2).toLinearMap).restrictScalars ℝ)).toContinuousLinearMap
  exact congrArg (fun T : E4 →L[ℝ] C2 => T w) (L.hasFDerivAt.comp z hD.hasFDerivAt).fderiv

private theorem matrixOfAction {G M H : KMat}
    (h : ∀ u : C2, Matrix.toEuclideanLin H u + Matrix.toEuclideanLin G (Matrix.toEuclideanLin M u) =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin G u)) :
    H = M * G - G * M := by
  apply (Matrix.toEuclideanLin : KMat ≃ₗ[ℂ] C2 →ₗ[ℂ] C2).injective
  ext u : 1
  have hmul (P Q : KMat) : Matrix.toEuclideanLin (P * Q) u =
      Matrix.toEuclideanLin P (Matrix.toEuclideanLin Q u) := by
    change WithLp.toLp 2 ((P * Q) *ᵥ WithLp.ofLp u) =
      WithLp.toLp 2 (P *ᵥ (Q *ᵥ WithLp.ofLp u))
    rw [Matrix.mulVec_mulVec]
  rw [map_sub, LinearMap.sub_apply, hmul M G, hmul G M]
  exact eq_sub_of_add_eq (h u)
private theorem coordinatesAlongLine {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : S4 → Y} {q : E4 → S4} {z w : E4}
    (hq : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) q z)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Y) g (q z)) :
    fderiv ℝ (g ∘ (q ∘ affineLine z w)) 0 1 =
      mvfderiv (𝓡 4) g (q z) (mfderiv 𝓘(ℝ, E4) (𝓡 4) q z w) := by
  have hq0 : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) q (affineLine z w 0) := by
    rw [affineLine_zero]
    exact hq
  have hg0 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Y) g ((q ∘ affineLine z w) 0) := by
    simpa only [Function.comp_apply, affineLine_zero] using hg
  have h := tangentMap_comp_at
    (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) hg0 (hq0.comp 0 (affineLine_mdiff z w))
  rw [qLine_tangent hq] at h
  have he := congrArg (fun T : TangentBundle 𝓘(ℝ, Y) Y => (T.snd : Y)) h
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Y) (g ∘ (q ∘ affineLine z w)) 0 (1 : ℝ) =
    mvfderiv (𝓡 4) g (q z) (mfderiv 𝓘(ℝ, E4) (𝓡 4) q z w) at he
  rwa [mfderiv_eq_fderiv] at he

run_cmd recordBoundary "TANGENT_GERM_AND_MATRIX_ACTION_CHAIN_RULES"

private theorem chartColumn_smoothAt (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (u₀ : C2) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun x => Bundle.TotalSpace.mk' C2 x
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ x u₀)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let _ : MemTrivializationAtlas e :=
    (inferInstance : MemTrivializationAtlas (S4LocalTwistedCharts.fundamentalChart E a))
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hp
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' C2 x u₀) p := by
    rw [Bundle.contMDiffAt_section]
    exact contMDiffAt_const
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem constantChartGerm (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (u₀ : C2) :
    ∃ σ : (x : S4) → E.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
        (fun x => Bundle.TotalSpace.mk' C2 x (σ x)) ∧
      (∀ᶠ x in 𝓝 p, σ x = (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ x u₀) := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
    (e.open_baseSet.mem_nhds hp)
  let σ : (x : S4) → E.Fiber x := fun x => χ x • e.symmL ℂ x u₀
  refine ⟨σ, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · simpa [σ, e] using χ.contMDiffAt.smul_section (chartColumn_smoothAt E a x (hχ hx) u₀)
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have hn : y ∉ support χ := fun hs => hy (subset_closure hs)
        simpa [Function.mem_support] using hn
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := C2)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [σ, hy, Bundle.zeroSection]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [σ, hx, e]

private theorem chartCoordinates_smoothAt (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (σ : (x : S4) → E.Fiber x)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun x => Bundle.TotalSpace.mk' C2 x (σ x)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, C2) ∞
      (fun x => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ x (σ x)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let _ : MemTrivializationAtlas e :=
    (inferInstance : MemTrivializationAtlas (S4LocalTwistedCharts.fundamentalChart E a))
  have hpoint : (⟨p, σ p⟩ : TotalSpace C2 E.Fiber) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hpoint).contMDiffAt
    (e.open_source.mem_nhds hpoint)
  have hc := (he.comp p hs).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with x hx
  exact e.continuousLinearMapAt_apply_of_mem ℂ hx (σ x)

private theorem mvfderiv_germ_const {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : S4} {f : S4 → Y} {a : Y} (he : f =ᶠ[𝓝 p] fun _ => a) :
    mvfderiv (𝓡 4) f p = 0 := by
  unfold mvfderiv
  rw [he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, Y)), mfderiv_const]
  simp

private theorem rankTwoDetColumns (x y : C2) :
    (x 0 * (EuclideanSpace.basisFun (Fin 2) ℂ 1) 1 - x 1 * (EuclideanSpace.basisFun (Fin 2) ℂ 1) 0) +
      ((EuclideanSpace.basisFun (Fin 2) ℂ 0) 0 * y 1 - (EuclideanSpace.basisFun (Fin 2) ℂ 0) 1 * y 0) =
      x 0 + y 1 := by
  simp [EuclideanSpace.basisFun_apply]

private theorem rankTwoDetUnit :
    (EuclideanSpace.basisFun (Fin 2) ℂ 0) 0 * (EuclideanSpace.basisFun (Fin 2) ℂ 1) 1 -
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) 1 * (EuclideanSpace.basisFun (Fin 2) ℂ 1) 0 = 1 := by
  simp [EuclideanSpace.basisFun_apply]

run_cmd recordBoundary "ACTUAL_NATIVE_CHART_BUMP_AND_DETERMINANT_COLUMNS"

set_option linter.unusedTactic false in
theorem the_actual_cyclic_connection_gives_the_axis_curvature_in_the_same_frame :
let Z := E4 × E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let b := S4StereographicMetric.basis;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (a : S4) (c : Bool) (y : E4) (N : Z → S4),
  (∀ z : Z, (N z : E5) =
    Real.cos ‖z.1‖ • (S4StereographicMetric.sphereMap c z.2 : E5) +
      Real.sinc ‖z.1‖ • ((S4StereographicMetric.conformalFactor z.2)⁻¹ •
        S4StereographicMetric.ambientDerivative c z.2 z.1)) →
  S4StereographicMetric.sphereMap c y ∈ RoundS4CyclicGeometry.axis →
  let q := fun z : E4 => N (z,y);
  let chart := S4LocalTwistedCharts.fundamentalChart E a;
  let col := fun (i : Fin 4) (z : E4) =>
    S4NativeProjectedConnection.tangentProjection (q z)
      (fderiv ℝ (fun x : E4 => (q x : E5)) z (b i));
  let Γ := fun (i : Fin 4) (z : E4) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q z) (col i z);
  let der := fun (i : Fin 4) (h : E4 → K) (z : E4) => fderiv ℝ h z (b i);
  let curvature := fun z : E4 => der 0 (Γ 1) z - der 1 (Γ 0) z +
    Γ 0 z * Γ 1 z - Γ 1 z * Γ 0 z;
  let tangential := {z : E4 | z 2 = 0 ∧ z 3 = 0};
  ∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θgen := 2 * Real.pi / (ν : ℝ);
  let R := RoundS4CyclicGeometry.sphereRotate θgen;
  let diagonal := fun θ : ℝ =>
    Matrix.diagonal ![Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)),
      Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))];
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (O : Set E4) (D : E4 → K),
    IsOpen O → (0 : E4) ∈ O →
    (∀ z ∈ O, q z ∈ chart.baseSet ∧ R (q z) ∈ chart.baseSet) →
    ContDiffOn ℝ ∞ D O →
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (Γ i) O) →
    (∀ z ∈ O, ∀ v : E.Fiber (q z),
      Matrix.toEuclideanLin (D z) ((chart.continuousLinearMapAt ℂ (q z)) v) =
        (chart.continuousLinearMapAt ℂ (R (q z))) (lift (q z) v)) →
    ContMDiffOn 𝓘(ℝ, E4) (𝓡 4) ∞ q O →
    ContMDiff (𝓡 4) (𝓡 4) ∞ R →
    (∀ (f : S4 → ℂ) (σ : (x : S4) → E.Fiber x),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (σ x)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun x => f x • σ x) p v =
          f p • A σ p v + (mvfderiv (𝓡 4) f p v) • σ p) →
    (∀ (σ : (x : S4) → E.Fiber x),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (σ x)) →
      ∃ τ : (x : S4) → E.Fiber x,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
          (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
        (∀ p : S4, τ (R p) = lift p (σ p)) ∧
        ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A τ (R p) (mfderiv (𝓡 4) (𝓡 4) R p v) = lift p (A σ p v)) →
    (∀ p ∈ chart.baseSet, ∀ v w : ASDSectors.SU2Model,
      E.determinant p ![chart.symmL ℂ p v, chart.symmL ℂ p w] =
        v 0 * w 1 - v 1 * w 0) →
    (∀ (σ τ : (x : S4) → E.Fiber x),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (σ x)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun x => E.determinant x ![σ x, τ x]) p v =
          E.determinant p ![A σ p v, τ p] + E.determinant p ![σ p, A τ p v]) →
    (∀ z ∈ O, z ∈ tangential → ∀ i : Fin 4, i < 2 →
      der i D z = D z * Γ i z - Γ i z * D z) ∧
    (∀ z ∈ O, ∀ i : Fin 4, Matrix.trace (Γ i z) = 0) ∧
    ∀ z ∈ O, z ∈ tangential →
      q z ∈ RoundS4CyclicGeometry.axis ∧ R (q z) = q z ∧
      D z * curvature z = curvature z * D z ∧ Matrix.trace (curvature z) = 0 ∧
      (D z = diagonal θgen →
        curvature z = Matrix.diagonal ![curvature z 0 0, -(curvature z 0 0)] ∧
        ∀ r : ℕ,
          D z ^ r = diagonal ((r : ℝ) * θgen) ∧
          Matrix.trace (D z ^ r * curvature z) =
            (Complex.exp (-Complex.I * (ell : ℂ) * (((r : ℝ) * θgen : ℝ) : ℂ)) -
              Complex.exp (Complex.I * (ell : ℂ) * (((r : ℝ) * θgen : ℝ) : ℂ))) *
                curvature z 0 0) := by
  classical
  intro Z K b E A a c y N hN hAxis q chart col Γ der curvature tangential ν ell hell0 hellν
    θgen R diagonal lift O D ho hOrigin hChart hD hΓ hLift hq hR hLeibniz hCovariance hDet hDetLeibniz
  have hCenter := S4ActualNormalChartsMatchTheFixedAxisTube.the_same_actual_local_normal_chart_matches_the_fixed_axis_tube
    E A a c y N hN hAxis
  have hy : y 2 = 0 ∧ y 3 = 0 := ⟨hCenter.2.1, hCenter.2.2.1⟩
  have hAxisSlice (z : E4) (ht : z ∈ tangential) : q z ∈ RoundS4CyclicGeometry.axis := by
    have hd := derivativeOnAxis c y z hy ht
    change (N (z, y) : E5) 3 = 0 ∧ (N (z, y) : E5) 4 = 0
    rw [hN (z, y)]
    have hc3 : (sphereMap c y : E5) 3 = 0 := hAxis.1
    have hc4 : (sphereMap c y : E5) 4 = 0 := hAxis.2
    change Real.cos ‖z‖ * (sphereMap c y : E5) 3 +
        Real.sinc ‖z‖ * ((conformalFactor y)⁻¹ * ambientDerivative c y z 3) = 0 ∧
      Real.cos ‖z‖ * (sphereMap c y : E5) 4 +
        Real.sinc ‖z‖ * ((conformalFactor y)⁻¹ * ambientDerivative c y z 4) = 0
    simp [hc3, hc4, hd.1, hd.2]
  have hqAt (z : E4) (hz : z ∈ O) : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) q z :=
    ((hq z hz).contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp)
  run_tac do liftM (recordBoundary "SAME_AXIS_SLICE_AND_NATIVE_MANIFOLD_DERIVATIVE")
  have hConnection : ∀ z ∈ O, z ∈ tangential → ∀ i : Fin 4, i < 2 →
      der i D z = D z * Γ i z - Γ i z * D z := by
    intro z hz ht i hi
    let p := q z
    let v := col i z
    let pR := R p
    let vR := mfderiv (𝓡 4) (𝓡 4) R p v
    let ql := q ∘ affineLine z (b i)
    have hp : p ∈ chart.baseSet := (hChart z hz).1
    have hpR : pR ∈ chart.baseSet := (hChart z hz).2
    have hqd := hqAt z hz
    have hRd : MDifferentiableAt (𝓡 4) (𝓡 4) R p := hR.contMDiffAt.mdifferentiableAt (by simp)
    have hCol : v = mfderiv 𝓘(ℝ, E4) (𝓡 4) q z (b i) :=
      projected_mfderiv hqd (b i)
    have hLine : ∀ᶠ t : ℝ in 𝓝 0, affineLine z (b i) t ∈ O ∧
        affineLine z (b i) t ∈ tangential :=
      tangentLineEventually ho hz ht i hi
    have hFix : R ∘ ql =ᶠ[𝓝 0] ql := by
      filter_upwards [hLine] with t htm
      exact RoundS4CyclicGeometry.axis_fixed θgen _ (hAxisSlice _ htm.2)
    have hPair : (⟨pR, vR⟩ : TangentBundle (𝓡 4) S4) = ⟨p, v⟩ := by
      change (⟨R p, mfderiv (𝓡 4) (𝓡 4) R p v⟩ : TangentBundle (𝓡 4) S4) = ⟨p, v⟩
      rw [hCol]
      exact rotation_tangent hqd hRd hFix
    have hGamma : S4FundamentalConnectionCoordinates.fundamentalGamma E A a pR vR = Γ i z :=
      congrArg (fun t : TangentBundle (𝓡 4) S4 =>
        S4FundamentalConnectionCoordinates.fundamentalGamma E A a t.proj t.snd) hPair
    have hq0 : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) q (affineLine z (b i) 0) := by
      rw [affineLine_zero]
      exact hqd
    have hTend : Tendsto ql (𝓝 0) (𝓝 p) := by
      simpa only [ql, Function.comp_apply, affineLine_zero] using
        (hq0.comp 0 (affineLine_mdiff z (b i))).continuousAt.tendsto
    apply matrixOfAction
    intro u₀
    obtain ⟨σ, hσ, hσgerm⟩ := constantChartGerm E a p hp u₀
    obtain ⟨τ, hτ, hτval, hτA⟩ := hCovariance σ hσ
    let coordσ : S4 → C2 := fun x => chart.continuousLinearMapAt ℂ x (σ x)
    let coordτ : S4 → C2 := fun x => chart.continuousLinearMapAt ℂ x (τ x)
    have hσcoord : coordσ =ᶠ[𝓝 p] fun _ => u₀ := by
      filter_upwards [hσgerm, chart.open_baseSet.mem_nhds hp] with x hx hxc
      change chart.continuousLinearMapAt ℂ x (σ x) = u₀
      rw [hx]
      exact chart.continuousLinearMapAt_symmL hxc u₀
    have hAσ : chart.continuousLinearMapAt ℂ p (A σ p v) = Matrix.toEuclideanLin (Γ i z) u₀ := by
      have h := S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion
        E A hLeibniz a chart.baseSet chart.open_baseSet (subset_refl _) σ hσ.contMDiffOn p hp v
      change chart.continuousLinearMapAt ℂ p (A σ p v) =
        mvfderiv (𝓡 4) coordσ p v + Matrix.toEuclideanLin (Γ i z) (coordσ p) at h
      rw [mvfderiv_germ_const hσcoord] at h
      simpa only [_root_.zero_apply, zero_add, hσcoord.self_of_nhds] using h
    have hτCoordLine : coordτ ∘ (R ∘ ql) =ᶠ[𝓝 0]
        (fun t => Matrix.toEuclideanLin (D (affineLine z (b i) t)) u₀) := by
      filter_upwards [hLine, hσcoord.comp_tendsto hTend] with t htm hst
      let x := affineLine z (b i) t
      change chart.continuousLinearMapAt ℂ (R (q x)) (τ (R (q x))) = _
      rw [hτval (q x)]
      exact (hLift x htm.1 (σ (q x))).symm.trans (congrArg (Matrix.toEuclideanLin (D x)) hst)
    have hτat : coordτ pR = Matrix.toEuclideanLin (D z) u₀ := by
      simpa only [Function.comp_apply, ql, affineLine_zero] using hτCoordLine.self_of_nhds
    have hτdiff : MDifferentiableAt (𝓡 4) 𝓘(ℝ, C2) coordτ pR :=
      (chartCoordinates_smoothAt E a pR hpR τ hτ.contMDiffAt).mdifferentiableAt (by simp)
    have hChain :
        fderiv ℝ (coordτ ∘ (R ∘ ql)) 0 1 = mvfderiv (𝓡 4) coordτ pR vR := by
      have he := coordinatesAlongLine (hRd.comp z hqd) hτdiff
        (w := b i)
      change fderiv ℝ (coordτ ∘ (R ∘ ql)) 0 1 =
        mvfderiv (𝓡 4) coordτ pR (mfderiv 𝓘(ℝ, E4) (𝓡 4) (R ∘ q) z (b i)) at he
      have hMv := mfderiv_comp_apply z hRd hqd (b i)
      exact he.trans (congrArg (mvfderiv (𝓡 4) coordτ pR) (hMv.trans
        (congrArg (mfderiv (𝓡 4) (𝓡 4) R p) hCol.symm)))
    have hDAt : DifferentiableAt ℝ D z :=
      ((hD z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have hDiffAction : DifferentiableAt ℝ (fun x => Matrix.toEuclideanLin (D x) u₀) z := by
      let L : KMat →L[ℝ] C2 := (((LinearMap.applyₗ (R := ℂ) (M := C2) (M₂ := C2) u₀).comp
        (Matrix.toEuclideanLin : KMat ≃ₗ[ℂ] C2 →ₗ[ℂ] C2).toLinearMap).restrictScalars ℝ).toContinuousLinearMap
      exact L.differentiableAt.comp z hDAt
    have hτder : mvfderiv (𝓡 4) coordτ pR vR = Matrix.toEuclideanLin (der i D z) u₀ :=
      hChain.symm.trans ((congrArg (fun L : ℝ →L[ℝ] C2 => L 1) hτCoordLine.fderiv_eq).trans
        ((lineDirectional (w := b i) hDiffAction).trans (matrixDerivative hDAt u₀)))
    have hAτ : chart.continuousLinearMapAt ℂ pR (A τ pR vR) =
        Matrix.toEuclideanLin (der i D z) u₀ +
          Matrix.toEuclideanLin (Γ i z) (Matrix.toEuclideanLin (D z) u₀) := by
      have h := S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion
        E A hLeibniz a chart.baseSet chart.open_baseSet (subset_refl _) τ hτ.contMDiffOn pR hpR vR
      change chart.continuousLinearMapAt ℂ pR (A τ pR vR) =
        mvfderiv (𝓡 4) coordτ pR vR +
         Matrix.toEuclideanLin (S4FundamentalConnectionCoordinates.fundamentalGamma E A a pR vR) (coordτ pR) at h
      rwa [hτder, hGamma, hτat] at h
    have hA := hτA p v
    change A τ pR vR = lift p (A σ p v) at hA
    rw [← hAτ, hA]
    exact (hLift z hz (A σ p v)).symm.trans (congrArg (Matrix.toEuclideanLin (D z)) hAσ)
  run_tac do liftM (recordBoundary "COVARIANCE_GAMMA_FROM_ORIGINAL_A_AND_LIFT")
  have hTrace : ∀ z ∈ O, ∀ i : Fin 4, Matrix.trace (Γ i z) = 0 := by
    intro z hz i
    let p := q z
    let v := col i z
    have hp : p ∈ chart.baseSet := (hChart z hz).1
    let e : Fin 2 → C2 := EuclideanSpace.basisFun (Fin 2) ℂ
    let frame : Fin 2 → (x : S4) → E.Fiber x := fun j x => chart.symmL ℂ x (e j)
    have hSections (j : Fin 2) := constantChartGerm E a p hp (e j)
    choose σ hσ hg using hSections
    have hDer (j : Fin 2) : A (σ j) p = A (frame j) p := by
      apply A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hσ j).contMDiffAt.mdifferentiableAt (by simp))
        ((chartColumn_smoothAt E a p hp (e j)).mdifferentiableAt (by simp)) Filter.univ_mem
      exact hg j
    have hdetGerm : (fun x => E.determinant x ![σ 0 x, σ 1 x]) =ᶠ[𝓝 p] fun _ => (1 : ℂ) := by
      filter_upwards [hg 0, hg 1, chart.open_baseSet.mem_nhds hp] with x hx0 hx1 hx
      change E.determinant x ![σ 0 x, σ 1 x] = 1
      rw [hx0, hx1, hDet x hx]
      exact rankTwoDetUnit
    have h := hDetLeibniz (σ 0) (σ 1) (hσ 0) (hσ 1) p v
    rw [mvfderiv_germ_const hdetGerm, _root_.zero_apply, hDer 0, hDer 1,
      (hg 0).self_of_nhds, (hg 1).self_of_nhds] at h
    let w₀ := chart.continuousLinearMapAt ℂ p (A (frame 0) p v)
    let w₁ := chart.continuousLinearMapAt ℂ p (A (frame 1) p v)
    have he₀ : chart.symmL ℂ p w₀ = A (frame 0) p v :=
      chart.symmL_continuousLinearMapAt hp _
    have he₁ : chart.symmL ℂ p w₁ = A (frame 1) p v :=
      chart.symmL_continuousLinearMapAt hp _
    change (0 : ℂ) = E.determinant p ![A (frame 0) p v, chart.symmL ℂ p (e 1)] +
      E.determinant p ![chart.symmL ℂ p (e 0), A (frame 1) p v] at h
    rw [← he₀, ← he₁, hDet p hp, hDet p hp, rankTwoDetColumns] at h
    have htrace : Matrix.trace (Γ i z) = w₀ 0 + w₁ 1 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      rfl
    exact htrace.trans h.symm
  run_tac do liftM (recordBoundary "DETERMINANT_COMPATIBILITY_GIVES_TRACE_ZERO")
  refine ⟨hConnection, hTrace, ?_⟩
  exact S4ActualAxisGaugeCurvatureCommutesWithItsLift.the_same_axis_cartan_curvature_commutes_with_the_actual_cyclic_lift
    E A a c y N hN hAxis ν ell hell0 hellν lift O D ho hOrigin hChart hD hΓ hLift hConnection hTrace

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualCyclicConnectionLawSuppliesAxisCurvature
