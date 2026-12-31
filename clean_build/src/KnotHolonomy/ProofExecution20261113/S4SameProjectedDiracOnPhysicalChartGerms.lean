import KnotHolonomy.ProofExecution20261113.S4ProjectedNativeDiracChartCompatibility
import KnotHolonomy.ProofExecution20261113.S4SameSpectralHeatNormalOperatorLocality

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameProjectedDiracOnPhysicalChartGerms

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B713:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f4ce53ef28c5_B713_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B713" then
    IO.FS.withFile "B713_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Sphere := S4StereographicMetric.S4

private abbrev physicalChart (c : Bool) : OpenPartialHomeomorph Sphere E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem physicalChart_exact (c : Bool) :
    (physicalChart c).target = Set.univ ∧
    (∀ t : E4, (physicalChart c).symm t = sphereMap c t) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (physicalChart c) (physicalChart c).source := by
  have h := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · exact ⟨RoundS4CyclicGeometry.chartZero_target,
      fun t => (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal t).trans (congrFun h.1 t),
      RoundS4CyclicGeometry.chartZeroOPH_smooth⟩
  · exact ⟨RoundS4CyclicGeometry.chartInfinity_target,
      fun t => (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal t).trans (congrFun h.2.1 t),
      RoundS4CyclicGeometry.chartInfinityOPH_smooth⟩

private theorem global_smooth_extension_of_chart_germ
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (chart : OpenPartialHomeomorph Sphere E4) (p : E4 → Sphere)
    (hTarget : chart.target = Set.univ) (hInv : ∀ t : E4, chart.symm t = p t)
    (hChart : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ chart chart.source) (hp : Continuous p)
    (Uchart : Set E4) (hOpen : IsOpen Uchart) (f : E4 → F)
    (hf : ContDiffOn ℝ ∞ f Uchart) (x : E4) (hx : x ∈ Uchart) :
    ∃ fGlob : Sphere → F, ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ fGlob ∧
      (fun t : E4 => fGlob (p t)) =ᶠ[𝓝 x] f := by
  have hInTarget (t : E4) : t ∈ chart.target := hTarget.symm ▸ Set.mem_univ t
  have hInSource (t : E4) : p t ∈ chart.source := by
    rw [← hInv t]
    exact chart.map_target (hInTarget t)
  have hBack (t : E4) : chart (p t) = t := by
    rw [← hInv t]
    exact chart.right_inv (hInTarget t)
  let chartRegion : Set Sphere := chart.source ∩ chart ⁻¹' Uchart
  have hRegion : IsOpen chartRegion := chart.isOpen_inter_preimage hOpen
  have hxRegion : p x ∈ chartRegion := by
    refine ⟨hInSource x, ?_⟩
    change chart (p x) ∈ Uchart
    rwa [hBack x]
  obtain ⟨β, _, hβ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) (p x)).mem_iff.mp (hRegion.mem_nhds hxRegion)
  let fGlob (q : Sphere) := β q • f (chart q)
  have hReadback : ContMDiffOn (𝓡 4) 𝓘(ℝ, F) ∞ (fun q : Sphere => f (chart q)) chartRegion :=
    hf.contMDiffOn.comp (hChart.mono inter_subset_left) (fun _ hq => hq.2)
  refine ⟨fGlob, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro q hq
    have hβq : q ∈ tsupport (β : Sphere → ℝ) := tsupport_smul_subset_left _ _ hq
    have hqRegion := hβ hβq
    exact β.contMDiffAt.smul ((hReadback q hqRegion).contMDiffAt (hRegion.mem_nhds hqRegion))
  · have hOne := β.eventuallyEq_one.comp_tendsto (hp.continuousAt (x := x))
    filter_upwards [hOne] with t hβt
    change β (p t) = 1 at hβt
    change β (p t) • f (chart (p t)) = f t
    rw [hβt, hBack t, one_smul]

private theorem operator_square_of_germ {X F : Type*} [TopologicalSpace X]
    (D : (X → F) → X → F)
    (hLocal : ∀ V : Set X, IsOpen V → ∀ f g : X → F, EqOn f g V → EqOn (D f) (D g) V)
    (x : X) (f g : X → F) (hfg : f =ᶠ[𝓝 x] g) :
    D f x = D g x ∧ D (D f) x = D (D g) x := by
  obtain ⟨V, hV, hOpen, hx⟩ := mem_nhds_iff.mp hfg
  have hOne := hLocal V hOpen f g (fun y hy => hV hy)
  exact ⟨hOne hx, hLocal V hOpen (D f) (D g) hOne hx⟩

section LocalOperators

variable {X C F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable [NormedSpace ℝ C] in
private abbrev physicalDirac
    (b : Fin 4 → X) (Ac : Bool → Fin 4 → X → C →L[ℂ] C) (Bc : Bool → X → C →L[ℂ] C)
    (G : X → WithLp 2 (C × C) →L[ℂ] F) (H : X → F →L[ℂ] WithLp 2 (C × C))
    (f : X → F) (x : X) : F :=
  let act := fun (s : Bool) (c : X → C) (y : X) =>
    (∑ i : Fin 4, Ac s i y (fderiv ℝ c y (b i))) + Bc s y (c y)
  let Dloc := fun (c : X → WithLp 2 (C × C)) (y : X) =>
    (WithLp.toLp 2
      (act true (fun z => (WithLp.ofLp (c z)).2) y,
       act false (fun z => (WithLp.ofLp (c z)).1) y) : WithLp 2 (C × C))
  G x (Dloc (fun y => H y (f y)) x)

variable [NormedSpace ℝ C] in
private theorem physicalDirac_eqOn
    (b : Fin 4 → X) (Ac : Bool → Fin 4 → X → C →L[ℂ] C) (Bc : Bool → X → C →L[ℂ] C)
    (G : X → WithLp 2 (C × C) →L[ℂ] F) (H : X → F →L[ℂ] WithLp 2 (C × C))
    (O : Set X) (hO : IsOpen O) (f g : X → F) (hfg : EqOn f g O) :
    EqOn (physicalDirac b Ac Bc G H f) (physicalDirac b Ac Bc G H g) O := by
  intro x hx
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ O := hO.mem_nhds hx
  have hLeft :
      (fun y => (WithLp.ofLp (H y (f y))).1) =ᶠ[𝓝 x]
        (fun y => (WithLp.ofLp (H y (g y))).1) :=
    hNear.mono fun y hy => congrArg (fun a => (WithLp.ofLp (H y a)).1) (hfg hy)
  have hRight :
      (fun y => (WithLp.ofLp (H y (f y))).2) =ᶠ[𝓝 x]
        (fun y => (WithLp.ofLp (H y (g y))).2) :=
    hNear.mono fun y hy => congrArg (fun a => (WithLp.ofLp (H y a)).2) (hfg hy)
  simp only [physicalDirac, hLeft.fderiv_eq, hRight.fderiv_eq, hfg hx]


end LocalOperators

run_cmd recordBoundary "NATIVE_OPEN_CHART_SMOOTH_EXTENSION_AND_GERM_SQUARE"

set_option linter.style.haveILetI false in
theorem the_same_projected_dirac_square_reads_the_actual_physical_smooth_germ :
    let S4StereographicMetric.S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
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
    (∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4StereographicMetric.S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4StereographicMetric.S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let VP := TwistedPlus E;
    let VM := TwistedMinus E;
    ∀ n : ℕ,
      let Camb := EuclideanSpace ℂ (Fin n);
      let Famb := EuclideanSpace ℂ (Fin (n+n));
      ∀ (IP : (p : S4StereographicMetric.S4) → VP p →ₗᵢ[ℂ] Camb) (IM : (p : S4StereographicMetric.S4) → VM p →ₗᵢ[ℂ] Camb)
        (JP : (p : S4StereographicMetric.S4) → Camb →ₗ[ℂ] VP p) (JM : (p : S4StereographicMetric.S4) → Camb →ₗ[ℂ] VM p)
        (XiAmb : WithLp 2 (Camb × Camb) ≃ₗᵢ[ℂ] Famb) (P : S4StereographicMetric.S4 → Famb →L[ℂ] Famb),
        (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
        (∀ p (y z : Camb), P p (XiAmb (WithLp.toLp 2 (y,z))) =
          XiAmb (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4StereographicMetric.S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4StereographicMetric.S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
    ∀ (a b : S4StereographicMetric.S4) (c : Bool),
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
    let cp := fun (j : B) (q : S4StereographicMetric.S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let cm := fun (j : B) (q : S4StereographicMetric.S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let coordP := fun (q : S4StereographicMetric.S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4StereographicMetric.S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Y i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Y i x))
    let invP := fun (q : S4StereographicMetric.S4) (v : C) => ∑ j : B, v j • cp j q
    let invM := fun (q : S4StereographicMetric.S4) (v : C) => ∑ j : B, v j • cm j q
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) → (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x))))) →
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) →
      ∀ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ H O →
      (∀ x ∈ O, ∀ u : Pair, H x (G x u) = u) →
      (∀ x ∈ O, (G x).comp (H x) = P (p x)) →
      (∀ x ∈ O, ∀ z w : C, G x (WithLp.toLp 2 (z,w)) =
        XiAmb (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) →
      (∀ x ∈ O, ∀ z w : Camb, H x (XiAmb (WithLp.toLp 2 (z,w))) =
        WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) →
      let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
      let Dloc := fun (f : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (act true (fun y => (WithLp.ofLp (f y)).2) x,
           act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
      let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
      let readP := fun (f : S4StereographicMetric.S4 → Famb) (q : S4StereographicMetric.S4) => JP q (WithLp.ofLp (XiAmb.symm (f q))).1
      let readM := fun (f : S4StereographicMetric.S4 → Famb) (q : S4StereographicMetric.S4) => JM q (WithLp.ofLp (XiAmb.symm (f q))).2
      let Dnat := fun (f : S4StereographicMetric.S4 → Famb) (q : S4StereographicMetric.S4) =>
        XiAmb (WithLp.toLp 2
          (IP q (S4TwistedDirac.diracMinus E A (readM f) q),
           IM q (S4TwistedDirac.diracPlus E A (readP f) q)))
      ∀ (Uchart : Set E4), IsOpen Uchart →
      ∀ (f : E4 → Famb), ContDiffOn ℝ ∞ f Uchart →
      ∀ x ∈ O, x ∈ Uchart →
        ∃ fGlob : S4StereographicMetric.S4 → Famb,
          ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ fGlob ∧
          (fun t : E4 => fGlob (p t)) =ᶠ[𝓝 x] f ∧
          ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (Dnat fGlob) ∧
          Dnat fGlob (p x) = Dp f x ∧
          Dnat (Dnat fGlob) (p x) = Dp (Dp f) x := by
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric VP VM n Camb Famb IP IM JP JM XiAmb P
    hJP hJM hP hIPSm hIMSm hJPSm hJMSm a b c Uplus Uminus p O B C CM Pair Y gInv
    cp cm coordP coordM DP DM γP γM invP invM
    Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue
    act Dloc Dp readP readM Dnat Uchart hUchart f hf x hxO hxU
  obtain ⟨hTarget, hInv, hChart⟩ := physicalChart_exact c
  obtain ⟨fGlob, hGlob, hGerm⟩ :=
    global_smooth_extension_of_chart_germ (physicalChart c) p hTarget hInv hChart
      (sphereMap_smooth c ∞).continuous Uchart hUchart f hf x hxU
  run_tac do liftM (recordBoundary "TRUE_GLOBAL_SMOOTH_COLUMN_WITH_SAME_STEREOGRAPHIC_GERM")
  obtain ⟨hDnatSmooth, _, _, _, hCompare⟩ :=
    S4ProjectedNativeDiracChartCompatibility.same_native_projected_dirac_has_exact_two_chart_applications_for_all_smooth_columns.{u}
      E A hA hC hMetric n IP IM JP JM XiAmb P
      hJP hJM hP hIPSm hIMSm hJPSm hJMSm a b c
      Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue fGlob hGlob
  run_tac do liftM (recordBoundary "ACTUAL_B661_SAME_GLOBAL_COLUMN_AND_BOTH_NATIVE_READS")
  have hLocal : ∀ V : Set E4, IsOpen V → ∀ g₁ g₂ : E4 → Famb,
      EqOn g₁ g₂ V → EqOn (Dp g₁) (Dp g₂) V :=
    physicalDirac_eqOn S4StereographicMetric.basis Ac Bc G H
  have hPhysical := operator_square_of_germ Dp hLocal x (fun t => fGlob (p t)) f hGerm
  have hNative := hCompare x hxO
  exact ⟨fGlob, hGlob, hGerm, hDnatSmooth, hNative.1.trans hPhysical.1, hNative.2.trans hPhysical.2⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameProjectedDiracOnPhysicalChartGerms
