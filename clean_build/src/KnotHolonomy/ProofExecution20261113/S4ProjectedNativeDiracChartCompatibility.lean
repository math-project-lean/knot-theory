import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicDiracOperator
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Geometry.Manifold.VectorBundle.Hom

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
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

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B661:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9b9e8cf88fdb_B661_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B661" then
    IO.FS.withFile "B661_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

namespace KnotHolonomy.ProofExecution20261113.S4ProjectedNativeDiracChartCompatibility

universe u

run_cmd recordBoundary "BEGIN"

private abbrev PhysicalE := EuclideanSpace ℝ (Fin 4)

private def coordinateDirac
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
    (A : Fin 4 → PhysicalE → C →L[ℂ] C) (B : PhysicalE → C →L[ℂ] C)
    (f : PhysicalE → C) (x : PhysicalE) : C :=
  (∑ i : Fin 4, A i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + B x (f x)

private theorem coordinateDirac_eqOn
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
    (A : Fin 4 → PhysicalE → C →L[ℂ] C) (B : PhysicalE → C →L[ℂ] C)
    {O : Set PhysicalE} (hO : IsOpen O) {f g : PhysicalE → C} (hfg : EqOn f g O) :
    EqOn (coordinateDirac A B f) (coordinateDirac A B g) O := by
  intro x hx
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [hO.mem_nhds hx] using fun y hy => hfg hy
  unfold coordinateDirac
  rw [h.fderiv_eq, hfg hx]

private def projectedDirac
    {C F : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Bool → Fin 4 → PhysicalE → C →L[ℂ] C) (B : Bool → PhysicalE → C →L[ℂ] C)
    (G : PhysicalE → WithLp 2 (C × C) →L[ℂ] F) (H : PhysicalE → F →L[ℂ] WithLp 2 (C × C))
    (f : PhysicalE → F) (x : PhysicalE) : F :=
  G x (WithLp.toLp 2
    (coordinateDirac (A true) (B true) (fun y => (WithLp.ofLp (H y (f y))).2) x,
     coordinateDirac (A false) (B false) (fun y => (WithLp.ofLp (H y (f y))).1) x))

private theorem projectedDirac_eqOn
    {C F : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Bool → Fin 4 → PhysicalE → C →L[ℂ] C) (B : Bool → PhysicalE → C →L[ℂ] C)
    (G : PhysicalE → WithLp 2 (C × C) →L[ℂ] F) (H : PhysicalE → F →L[ℂ] WithLp 2 (C × C))
    {O : Set PhysicalE} (hO : IsOpen O) {f g : PhysicalE → F} (hfg : EqOn f g O) :
    EqOn (projectedDirac A B G H f) (projectedDirac A B G H g) O := by
  have hp : EqOn (fun y => (WithLp.ofLp (H y (f y))).1)
      (fun y => (WithLp.ofLp (H y (g y))).1) O :=
    fun y hy => congrArg (fun z : F => (WithLp.ofLp (H y z)).1) (hfg hy)
  have hm : EqOn (fun y => (WithLp.ofLp (H y (f y))).2)
      (fun y => (WithLp.ofLp (H y (g y))).2) O :=
    fun y hy => congrArg (fun z : F => (WithLp.ofLp (H y z)).2) (hfg hy)
  intro x hx
  exact congrArg (fun q : C × C => G x (WithLp.toLp 2 q))
    (congrArg₂ Prod.mk (coordinateDirac_eqOn (A true) (B true) hO hm hx)
      (coordinateDirac_eqOn (A false) (B false) hO hp hx))

section CovariantReadout

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {T : Type*} [TopologicalSpace T] {I : ModelWithCorners ℝ N T}
  {M : Type*} [TopologicalSpace M] [ChartedSpace T M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (Bundle.TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

private theorem covariant_real_linear (D : CovariantDerivative I F V)
    (s t : (q : M) → V q) (a b : ℝ) (q : M)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x => Bundle.TotalSpace.mk' F x (s x)))
    (ht : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x => Bundle.TotalSpace.mk' F x (t x))) :
    D (a • s + b • t) q = a • D s q + b • D t q := by
  have hs' := hs.mdifferentiableAt (x := q) (by simp)
  have ht' := ht.mdifferentiableAt (x := q) (by simp)
  have has : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x => Bundle.TotalSpace.mk' F x ((a • s) x)) :=
    hs.const_smul_section
  have hbt : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x => Bundle.TotalSpace.mk' F x ((b • t) x)) :=
    ht.const_smul_section
  rw [D.isCovariantDerivativeOnUniv.add (has.mdifferentiableAt (x := q) (by simp))
    (hbt.mdifferentiableAt (x := q) (by simp)),
    D.isCovariantDerivativeOnUniv.smul_const a hs', D.isCovariantDerivativeOnUniv.smul_const b ht']

private theorem covariant_zero_germ [IsManifold I 1 M] (D : CovariantDerivative I F V)
    (s : (q : M) → V q) (q : M)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x => Bundle.TotalSpace.mk' F x (s x)))
    (hzero : ∀ᶠ x in 𝓝 q, s x = 0) :
    D s q = 0 := by
  have he : D s q = D (0 : (x : M) → V x) q :=
    D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hs.mdifferentiableAt (x := q) (by simp))
      (mdifferentiableAt_zeroSection ..) Filter.univ_mem hzero
  rw [he, D.zero]
  rfl

private theorem ambient_postcompose
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : M → U} (L : U →L[ℝ] W)
    (hf : ContMDiff I 𝓘(ℝ, U) ∞ f) :
    ContMDiff I 𝓘(ℝ, W) ∞ (fun q => L (f q)) :=
  L.contDiff.contMDiff.comp hf

end CovariantReadout

run_cmd recordBoundary "PHYSICAL_GERM_AND_NATIVE_COVARIANT_LINEARITY"

private def compatibilityClaim : Prop :=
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

section NativeContractionProof

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem same_native_projected_dirac_has_exact_two_chart_applications_for_all_smooth_columns : compatibilityClaim.{u} := by
  unfold compatibilityClaim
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
    act Dloc Dp readP readM Dnat
  have real_action_continuous (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :
      ContinuousSMul ℝ V := inferInstance
  letI : ∀ q : S4, ContinuousSMul ℝ (VP q) :=
    fun q => real_action_continuous (TwistedPlus E q)
  letI : ∀ q : S4, ContinuousSMul ℝ (VM q) :=
    fun q => real_action_continuous (TwistedMinus E q)
  let DirP := S4TwistedDirac.diracPlus E A
  let DirM := S4TwistedDirac.diracMinus E A
  let Xinv := XiAmb.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let inputP : Famb →L[ℝ] Camb := (WithLp.fstL 2 ℝ Camb Camb).comp Xinv
  let inputM : Famb →L[ℝ] Camb := (WithLp.sndL 2 ℝ Camb Camb).comp Xinv
  let pack : (Camb × Camb) →L[ℝ] Famb :=
    (XiAmb.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Camb Camb).symm.toContinuousLinearMap
  let output (q : S4) : (VP q × VM q) →ₗ[ℝ] Famb :=
    pack.toLinearMap.comp
      (((IP q).toLinearMap.restrictScalars ℝ).prodMap ((IM q).toLinearMap.restrictScalars ℝ))
  have hReadPSm (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (readP f q)) := by
    have hInput := ambient_postcompose inputP hf
    exact hJPSm.comp (contMDiff_id.prodMk hInput)
  have hReadMSm (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (readM f q)) := by
    have hInput := ambient_postcompose inputM hf
    exact hJMSm.comp (contMDiff_id.prodMk hInput)
  have hNativeSm (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f) :
      ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (Dnat f) := by
    have hOutP : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (DirM (readM f) q)) :=
      S4TwistedDiracSmooth.dirac_smooth_sections.2 E A hA hC (readM f) (hReadMSm f hf)
    have hOutM : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (DirP (readP f) q)) :=
      S4TwistedDiracSmooth.dirac_smooth_sections.1 E A hA hC (readP f) (hReadPSm f hf)
    exact ambient_postcompose pack ((hIPSm.comp hOutP).prodMk_space (hIMSm.comp hOutM))
  have hNativeProj (f : S4 → Famb) (q : S4) : P q (Dnat f q) = Dnat f q := by
    let y := DirM (readM f) q
    let z := DirP (readP f) q
    change P q (XiAmb (WithLp.toLp 2 (IP q y, IM q z))) =
      XiAmb (WithLp.toLp 2 (IP q y, IM q z))
    rw [hP q (IP q y) (IM q z), hJP q y, hJM q z]
  run_tac do liftM (recordBoundary "ACTUAL_NATIVE_J_READ_DIRAC_I_SMOOTH_AND_PROJECTED")

  have hZeroGerm (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f) (q : S4)
      (h : f =ᶠ[𝓝 q] (fun _ => 0)) : Dnat f q = 0 := by
    have hp : ∀ᶠ x in 𝓝 q, readP f x = 0 := by
      filter_upwards [h] with x hx
      change JP x (inputP (f x)) = 0
      change f x = 0 at hx
      rw [hx, map_zero, map_zero]
    have hm : ∀ᶠ x in 𝓝 q, readM f x = 0 := by
      filter_upwards [h] with x hx
      change JM x (inputM (f x)) = 0
      change f x = 0 at hx
      rw [hx, map_zero, map_zero]
    have hP0 : DirP (readP f) q = 0 := by
      change S4TwistedDiracContraction.cliffordContractPlus E q (DP (readP f) q) = 0
      rw [covariant_zero_germ DP (readP f) q (hReadPSm f hf) hp]
      exact (S4TwistedDiracContraction.cliffordContractPlus E q).map_zero
    have hM0 : DirM (readM f) q = 0 := by
      change S4TwistedDiracContraction.cliffordContractMinus E q (DM (readM f) q) = 0
      rw [covariant_zero_germ DM (readM f) q (hReadMSm f hf) hm]
      exact (S4TwistedDiracContraction.cliffordContractMinus E q).map_zero
    change output q (DirM (readM f) q, DirP (readP f) q) = 0
    rw [hP0, hM0]
    exact (output q).map_zero
  have hOffSupport (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f)
      (q : S4) (hq : q ∉ tsupport f) : Dnat f q = 0 ∧ Dnat (Dnat f) q = 0 := by
    have hFirst (x : S4) (hx : x ∉ tsupport f) : Dnat f x = 0 :=
      hZeroGerm f hf x (notMem_tsupport_iff_eventuallyEq.mp hx)
    refine ⟨hFirst q hq, hZeroGerm (Dnat f) (hNativeSm f hf) q ?_⟩
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hq] with x hx
    exact hFirst x hx
  have hNativeLinear (f g : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f)
      (hg : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ g) (α β : ℝ) (q : S4) :
      Dnat (fun x => α • f x + β • g x) q = α • Dnat f q + β • Dnat g q := by
    have hp : readP (fun x => α • f x + β • g x) = α • readP f + β • readP g := by
      funext x
      let L : Famb →ₗ[ℝ] VP x := ((JP x).restrictScalars ℝ).comp inputP.toLinearMap
      change L (α • f x + β • g x) = α • L (f x) + β • L (g x)
      simp only [map_add, map_smul]
    have hm : readM (fun x => α • f x + β • g x) = α • readM f + β • readM g := by
      funext x
      let L : Famb →ₗ[ℝ] VM x := ((JM x).restrictScalars ℝ).comp inputM.toLinearMap
      change L (α • f x + β • g x) = α • L (f x) + β • L (g x)
      simp only [map_add, map_smul]
    have hDirP : DirP (α • readP f + β • readP g) q =
        α • DirP (readP f) q + β • DirP (readP g) q := by
      let L := (S4TwistedDiracContraction.cliffordContractPlus E q).restrictScalars ℝ
      change L (DP (α • readP f + β • readP g) q) =
        α • L (DP (readP f) q) + β • L (DP (readP g) q)
      rw [covariant_real_linear DP (readP f) (readP g) α β q (hReadPSm f hf) (hReadPSm g hg),
        map_add, map_smul, map_smul]
    have hDirM : DirM (α • readM f + β • readM g) q =
        α • DirM (readM f) q + β • DirM (readM g) q := by
      let L := (S4TwistedDiracContraction.cliffordContractMinus E q).restrictScalars ℝ
      change L (DM (α • readM f + β • readM g) q) =
        α • L (DM (readM f) q) + β • L (DM (readM g) q)
      rw [covariant_real_linear DM (readM f) (readM g) α β q (hReadMSm f hf) (hReadMSm g hg),
        map_add, map_smul, map_smul]
    let k : S4 → Famb := fun x => α • f x + β • g x
    change output q (DirM (readM k) q, DirP (readP k) q) =
      α • output q (DirM (readM f) q, DirP (readP f) q) +
      β • output q (DirM (readM g) q, DirP (readP g) q)
    have hkp : readP k = α • readP f + β • readP g := hp
    have hkm : readM k = α • readM f + β • readM g := hm
    rw [hkp, hkm, hDirP, hDirM]
    change output q (α • (DirM (readM f) q, DirP (readP f) q) +
      β • (DirM (readM g) q, DirP (readP g) q)) = _
    simp only [map_add, map_smul]
  run_tac do liftM (recordBoundary "ACTUAL_NATIVE_SUPPORT_SQUARE_AND_REAL_LINEARITY")
  have hUplus : IsOpen Uplus :=
    (S4LocalTwistedCharts.plusChart a).open_baseSet.inter
      (S4LocalTwistedCharts.fundamentalChart E b).open_baseSet
  have hUminus : IsOpen Uminus :=
    (S4LocalTwistedCharts.minusChart a).open_baseSet.inter
      (S4LocalTwistedCharts.fundamentalChart E b).open_baseSet
  have hO : IsOpen O :=
    (hUplus.inter hUminus).preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  obtain ⟨AP, AM, BP, BM, hAP, hAM, hBP, hBM, _hPSm, _hBSm, _hSymbol, hCoordP, hCoordM⟩ :=
    S4TwistedStereographicDiracOperator.exists_actual_smooth_chiral_stereographic_dirac_operators
      E A hA hC hMetric a b c
  have hAPeq : AP = Ac false := by
    funext i x
    apply ContinuousLinearMap.ext
    intro v
    exact (hAP i x v).trans (hAcValue i x v).1.symm
  have hAMeq : AM = Ac true := by
    funext i x
    apply ContinuousLinearMap.ext
    intro v
    exact (hAM i x v).trans (hAcValue i x v).2.symm
  have hBPeq : BP = Bc false := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    have h₁ : BP x v = ∑ i : Fin 4, AP i x (∑ j : B, v j • γP i j x) := hBP x v
    have h₂ : Bc false x v = ∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x) := (hBcValue x v).1
    rw [hAPeq] at h₁
    exact h₁.trans h₂.symm
  have hBMeq : BM = Bc true := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    have h₁ : BM x v = ∑ i : Fin 4, AM i x (∑ j : B, v j • γM i j x) := hBM x v
    have h₂ : Bc true x v = ∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x) := (hBcValue x v).2
    rw [hAMeq] at h₁
    exact h₁.trans h₂.symm
  have hRecP (q : S4) (hq : q ∈ Uplus) (v : VP q) : invP q (coordP q v) = v :=
    ((S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 q hq).2 v |>.1
  have hRecM (q : S4) (hq : q ∈ Uminus) (v : VM q) : invM q (coordM q v) = v :=
    ((S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 q hq).2 v |>.1
  run_tac do liftM (recordBoundary "SAME_B305_COEFFICIENTS_AND_ORIGINAL_UNITARY_RECONSTRUCTION")
  have hApply (f : S4 → Famb) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f) :
      EqOn (fun x : E4 => Dnat f (p x)) (Dp (fun x : E4 => f (p x))) O := by
    let fP (x : E4) : C := coordP (p x) (readP f (p x))
    let fM (x : E4) : C := coordM (p x) (readM f (p x))
    let hP (x : E4) : C := (WithLp.ofLp (H x (f (p x)))).1
    let hM (x : E4) : C := (WithLp.ofLp (H x (f (p x)))).2
    have hNativeP := (hCoordP (readP f) (hReadPSm f hf).contMDiffOn).2
    have hNativeM := (hCoordM (readM f) (hReadMSm f hf).contMDiffOn).2
    have hReads : EqOn (fun x : E4 => H x (f (p x)))
        (fun x : E4 => (WithLp.toLp 2 (fP x, fM x) : Pair)) O := by
      intro x hx
      let v := XiAmb.symm (f (p x))
      let y : Camb := (WithLp.ofLp v).1
      let z : Camb := (WithLp.ofLp v).2
      have hv : XiAmb (WithLp.toLp 2 (y,z)) = f (p x) := by
        change XiAmb (XiAmb.symm (f (p x))) = f (p x)
        exact XiAmb.apply_symm_apply _
      have hr : H x (XiAmb (WithLp.toLp 2 (y,z))) = WithLp.toLp 2 (fP x, fM x) :=
        hHValue x hx y z
      rw [hv] at hr
      exact hr
    have heP : EqOn hP fP O :=
      fun x hx => congrArg (fun u : Pair => (WithLp.ofLp u).1) (hReads hx)
    have heM : EqOn hM fM O :=
      fun x hx => congrArg (fun u : Pair => (WithLp.ofLp u).2) (hReads hx)
    intro x hx
    have hqx : p x ∈ Uplus ∩ Uminus := hx
    have hp : coordM (p x) (DirP (readP f) (p x)) = coordinateDirac AP BP fP x :=
      hNativeP x hx
    have hm : coordP (p x) (DirM (readM f) (p x)) = coordinateDirac AM BM fM x :=
      hNativeM x hx
    rw [hAPeq, hBPeq] at hp
    rw [hAMeq, hBMeq] at hm
    have hrP : coordinateDirac (Ac false) (Bc false) hP x =
        coordM (p x) (DirP (readP f) (p x)) :=
      (coordinateDirac_eqOn (Ac false) (Bc false) hO heP hx).trans hp.symm
    have hrM : coordinateDirac (Ac true) (Bc true) hM x =
        coordP (p x) (DirM (readM f) (p x)) :=
      (coordinateDirac_eqOn (Ac true) (Bc true) hO heM hx).trans hm.symm
    change Dnat f (p x) =
      G x (WithLp.toLp 2 (coordinateDirac (Ac true) (Bc true) hM x,
        coordinateDirac (Ac false) (Bc false) hP x))
    rw [hrM, hrP, hGValue x hx,
      hRecP (p x) hqx.1 (DirM (readM f) (p x)),
      hRecM (p x) hqx.2 (DirP (readP f) (p x))]
  run_tac do liftM (recordBoundary "FIRST_PHYSICAL_APPLICATION_OF_SAME_NATIVE_DIRAC")
  intro f hf
  refine ⟨hNativeSm f hf, hNativeProj f, hOffSupport f hf,
    (fun g hg α β q => hNativeLinear f g hf hg α β q), ?_⟩
  intro x hx
  have hFirst := hApply f hf
  have hSecond := hApply (Dnat f) (hNativeSm f hf)
  have hGerm : EqOn (Dp (fun y : E4 => Dnat f (p y)))
      (Dp (Dp (fun y : E4 => f (p y)))) O :=
    projectedDirac_eqOn Ac Bc G H hO hFirst
  exact ⟨hFirst hx, (hSecond hx).trans (hGerm hx)⟩

end NativeContractionProof

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ProjectedNativeDiracChartCompatibility
