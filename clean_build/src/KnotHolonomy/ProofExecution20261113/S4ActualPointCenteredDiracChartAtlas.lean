import KnotHolonomy.ProofExecution20261113.S4SameNativeSpectralWeightedChartEquations
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedKernelChartFrames
import KnotHolonomy.ProofExecution20261113.S4ProjectedNativeDiracChartCompatibility

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualPointCenteredDiracChartAtlas

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B686:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_60a6acfc12d8_B686_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B686" then
    IO.FS.withFile "B686_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private theorem actualZeroChart (x : E4) :
    sphereMap false x = RoundS4CyclicGeometry.chartZero x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (2 * x j) / (1 + ‖x‖ ^ 2) = (RoundS4CyclicGeometry.chartZeroAmbient x).ofLp j.succ
    fin_cases j <;> rfl

private theorem actualInfinityChart (x : E4) :
    sphereMap true x = RoundS4CyclicGeometry.chartInfinity x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (2 * S4StereographicMetric.reflection x j) / (1 + ‖x‖ ^ 2) =
      (RoundS4CyclicGeometry.chartInfinityAmbient x).ofLp j.succ
    fin_cases j <;>
      simp [S4StereographicMetric.reflection, RoundS4CyclicGeometry.chartInfinityAmbient]

private theorem negativeNorth_ne_north :
    -RoundS4CyclicGeometry.north ≠ RoundS4CyclicGeometry.north := by
  intro h
  have h0 : -(1 : ℝ) = 1 := by
    simpa [RoundS4CyclicGeometry.north] using congrArg (fun v : E5 => v 0) h
  norm_num at h0

private theorem sphereMap_covers_actual_branches (q : S4StereographicMetric.S4) :
    ∃ c : Bool, ∃ x : E4, sphereMap c x = q := by
  by_cases h : (q : E5) = -RoundS4CyclicGeometry.north
  · have hNorth : (q : E5) ≠ RoundS4CyclicGeometry.north := by
      rw [h]
      exact negativeNorth_ne_north
    refine ⟨true, RoundS4CyclicGeometry.chartInfinityOPH q, ?_⟩
    exact (actualInfinityChart _).trans (RoundS4CyclicGeometry.chartInfinity_leftInverse q hNorth)
  · refine ⟨false, RoundS4CyclicGeometry.chartZeroOPH q, ?_⟩
    exact (actualZeroChart _).trans (RoundS4CyclicGeometry.chartZero_leftInverse q h)

run_cmd recordBoundary "BOTH_ACTUAL_STEREOGRAPHIC_BRANCHES_COVER_THE_SPHERE"

private def exactNativePointCenteredChartAtlas : Prop :=
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let VP := TwistedPlus E;
    let VM := TwistedMinus E;
    ∀ n : ℕ,
      let Camb := EuclideanSpace ℂ (Fin n);
      let Famb := EuclideanSpace ℂ (Fin (n+n));
      ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] Camb) (IM : (p : S4) → VM p →ₗᵢ[ℂ] Camb)
        (JP : (p : S4) → Camb →ₗ[ℂ] VP p) (JM : (p : S4) → Camb →ₗ[ℂ] VM p)
        (XiAmb : WithLp 2 (Camb × Camb) ≃ₗᵢ[ℂ] Famb) (P : S4 → Famb →L[ℂ] Famb),
        (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
        (∀ p (y z : Camb), P p (XiAmb (WithLp.toLp 2 (y,z))) =
          XiAmb (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
    (∀ q : S4, ∃ (c : Bool) (x : E4),
      sphereMap c x = q ∧
        x ∈ sphereMap c ⁻¹' (S4LocalTwistedCharts.plusBase E q q ∩ S4LocalTwistedCharts.minusBase E q q)) ∧
    ∀ (a b : S4) (c : Bool),
    let Uplus := S4LocalTwistedCharts.plusBase E a b
    let Uminus := S4LocalTwistedCharts.minusBase E a b
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let cm := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let coordP := fun (q : S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Y i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Y i x))
    let invP := fun (q : S4) (v : C) => ∑ j : B, v j • cp j q
    let invM := fun (q : S4) (v : C) => ∑ j : B, v j • cm j q
    IsOpen O ∧
    ∃ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) ∧ (∀ s, ContDiffOn ℝ ∞ (Bc s) O) ∧
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x))))) ∧
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) ∧
      ∃ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G O ∧ ContDiffOn ℝ ∞ H O ∧
      (∀ x ∈ O, ∀ u : Pair, H x (G x u) = u) ∧
      (∀ x ∈ O, (G x).comp (H x) = P (p x)) ∧
      (∀ x ∈ O, ∀ z w : C, G x (WithLp.toLp 2 (z,w)) =
        XiAmb (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) ∧
      (∀ x ∈ O, ∀ z w : Camb, H x (XiAmb (WithLp.toLp 2 (z,w))) =
        WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) ∧
      let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
      let Dloc := fun (f : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (act true (fun y => (WithLp.ofLp (f y)).2) x,
           act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
      let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
      let readP := fun (f : S4 → Famb) (q : S4) => JP q (WithLp.ofLp (XiAmb.symm (f q))).1
      let readM := fun (f : S4 → Famb) (q : S4) => JM q (WithLp.ofLp (XiAmb.symm (f q))).2
      let Dnat := fun (f : S4 → Famb) (q : S4) =>
        XiAmb (WithLp.toLp 2
          (IP q (S4TwistedDirac.diracMinus E A (readM f) q),
           IM q (S4TwistedDirac.diracPlus E A (readP f) q)))
      ∀ (f : S4 → Famb),
        ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f →
        ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (Dnat f) ∧
        (∀ q : S4, P q (Dnat f q) = Dnat f q) ∧
        (∀ q : S4, q ∉ tsupport f → Dnat f q = 0 ∧ Dnat (Dnat f) q = 0) ∧
        (∀ (g : S4 → Famb), ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ g →
          ∀ (α β : ℝ) (q : S4),
            Dnat (fun z => α • f z + β • g z) q = α • Dnat f q + β • Dnat g q) ∧
        ∀ x ∈ O,
          Dnat f (p x) = Dp (fun y : E4 => f (p y)) x ∧
          Dnat (Dnat f) (p x) = Dp (Dp (fun y : E4 => f (p y))) x

theorem original_dirac_has_the_same_physical_coefficients_and_frames_at_every_centre : exactNativePointCenteredChartAtlas.{u} := by
  unfold exactNativePointCenteredChartAtlas
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeibniz hMetric VP VM n Camb Famb IP IM JP JM XiAmb P
    hJP hJM hProjection hIP hIM hJPSmooth hJMSmooth
  constructor
  · intro q
    obtain ⟨c, x, hx⟩ := sphereMap_covers_actual_branches q
    refine ⟨c, x, hx, ?_⟩
    change sphereMap c x ∈ plusBase E q q ∩ minusBase E q q
    rw [hx]
    exact ⟨plus_base_cover E q, minus_base_cover E q⟩
  · intro a b c Uplus Uminus p O B C CM Pair Y gInv cp cm coordP coordM DP DM γP γM invP invM
    have hOpen : IsOpen O :=
      ((plus_base_open E a b).inter (minus_base_open E a b)).preimage
        (sphereMap_smooth c ∞).continuous
    obtain ⟨Aplus, Aminus, BlowerPlus, BlowerMinus, hAPlus, hAMinus, hBPlus, hBMinus,
        hASmooth, hBSmooth, _⟩ :=
      S4SameNativeSpectralWeightedChartEquations.same_native_closed_dirac_eigen_graph_gives_both_weighted_chart_equations
        E A hA hLeibniz hMetric a b c
    let Ac : Bool → Fin 4 → E4 → CM
      | false => Aplus
      | true => Aminus
    let Bc : Bool → E4 → CM
      | false => BlowerPlus
      | true => BlowerMinus
    have hAcSmooth (s : Bool) (i : Fin 4) : ContDiffOn ℝ ∞ (Ac s i) O := by
      cases s
      · exact (hASmooth i).1
      · exact (hASmooth i).2
    have hBcSmooth (s : Bool) : ContDiffOn ℝ ∞ (Bc s) O := by
      cases s
      · exact hBSmooth.1
      · exact hBSmooth.2
    have hPrincipal (i : Fin 4) (x : E4) (v : C) :
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x)))) :=
      ⟨hAPlus i x v, hAMinus i x v⟩
    have hLower (x : E4) (v : C) :
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x)) :=
      ⟨hBPlus x v, hBMinus x v⟩
    run_tac do liftM (recordBoundary "B590_SAME_ACTUAL_CHIRAL_COEFFICIENTS_AND_SIGNS")
    obtain ⟨_, G, H, hGSmooth, hHSmooth, hGValues, hHValues, hHG, hGH, _⟩ :=
      S4NativeProjectedKernelChartFrames.same_native_projection_has_smooth_two_way_physical_chart_coordinates
        E n IP IM JP JM XiAmb P hJP hJM hProjection hIP hIM hJPSmooth hJMSmooth a b c
    have hGHMap (x : E4) (hx : x ∈ O) : (G x).comp (H x) = P (p x) :=
      ContinuousLinearMap.ext (hGH x hx)
    run_tac do liftM (recordBoundary "B628_SAME_FORWARD_AND_BACKWARD_AMBIENT_FRAMES")
    have hNative :=
      S4ProjectedNativeDiracChartCompatibility.same_native_projected_dirac_has_exact_two_chart_applications_for_all_smooth_columns
        E A hA hLeibniz hMetric n IP IM JP JM XiAmb P hJP hJM hProjection
        hIP hIM hJPSmooth hJMSmooth a b c Ac Bc hAcSmooth hBcSmooth hPrincipal hLower
        G H hGSmooth hHSmooth hHG hGHMap hGValues hHValues
    run_tac do liftM (recordBoundary "B661_SAME_LITERAL_NATIVE_DIRAC_AND_ITS_ORDERED_SQUARE")
    exact ⟨hOpen, Ac, Bc, hAcSmooth, hBcSmooth, hPrincipal, hLower,
      G, H, hGSmooth, hHSmooth, hHG, hGHMap, hGValues, hHValues, hNative⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualPointCenteredDiracChartAtlas
