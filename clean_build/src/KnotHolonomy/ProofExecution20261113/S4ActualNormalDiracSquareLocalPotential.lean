import KnotHolonomy.ProofExecution20261113.S4OriginalDiracSquareHasItsNormalCovariantTrace
import KnotHolonomy.ProofExecution20261113.S4OriginalFundamentalCurvatureNormalCliffordContraction
import KnotHolonomy.ProofExecution20261113.S4SameUnitaryCovariantDerivativesInNormalCoordinates
import KnotHolonomy.ProofExecution20261113.S4ActualChiralGaugeCliffordPotentialInUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4SamePhysicalNormalCapSliceFields
import KnotHolonomy.ProofExecution20261113.S4SameProjectedDiracOnPhysicalChartGerms
import KnotHolonomy.ProofExecution20261113.S4SameFundamentalCurvatureInNormalCoordinates
import KnotHolonomy.ProofExecution20261113.S4SameJointNormalMetricAndRadialVolumeJet

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Manifold ContDiff NNReal TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
-- The registered type retains the native Dnat, half-density and radial transport lets.
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualNormalDiracSquareLocalPotential

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B733:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_73b0a3130c35_B733_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private abbrev Coord4 := S4StereographicMetric.E4
private abbrev NormalProduct := Coord4 × Coord4

private theorem first_slot_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : NormalProduct → V) (x y : Coord4) (hf : DifferentiableAt ℝ f (x,y)) (v : Coord4) :
    fderiv ℝ (fun t : Coord4 => f (t,y)) x v = fderiv ℝ f (x,y) (v, (0 : Coord4)) := by
  have hIn : HasFDerivAt (fun t : Coord4 => (t, y))
      ((ContinuousLinearMap.id ℝ Coord4).prod (0 : Coord4 →L[ℝ] Coord4)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have h := (hf.hasFDerivAt.comp x hIn).fderiv
  exact DFunLike.congr_fun h v

private theorem direction_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O : Set NormalProduct} (hO : IsOpen O) {f : NormalProduct → V}
    (hf : ContDiffOn ℝ ∞ f O) (v : NormalProduct) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) O :=
  (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

private theorem fderiv_read_column {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (L : V →L[ℂ] W)
    (Q : NormalProduct → V →L[ℂ] V) (x y v : Coord4) (ξ : V)
    (hQ : DifferentiableAt ℝ Q (x,y)) :
    fderiv ℝ (fun t : Coord4 => L (Q (t,y) ξ)) x v =
      L (fderiv ℝ Q (x,y) (v,(0 : Coord4)) ξ) := by
  let A := (L.restrictScalars ℝ).comp ((ContinuousLinearMap.apply ℂ V ξ).restrictScalars ℝ)
  change fderiv ℝ (fun t : Coord4 => A (Q (t, y))) x v =
    A (fderiv ℝ Q (x, y) (v, (0 : Coord4)))
  have h : fderiv ℝ (fun w : NormalProduct => A (Q w)) (x, y) =
      A.comp (fderiv ℝ Q (x, y)) := (A.hasFDerivAt.comp (x,y) hQ.hasFDerivAt).fderiv
  rw [first_slot_derivative (fun w : NormalProduct => A (Q w)) x y
    (A.differentiableAt.comp (x,y) hQ), h]
  rfl

private theorem complex_apply_smooth_on
    {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    {s : Set X} {A : X → V →L[ℂ] W} {f : X → V}
    (hA : ContDiffOn ℝ ∞ A s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x => A x (f x)) s := by
  let R := (ContinuousLinearMap.restrictScalarsIsometry ℂ V W ℝ ℝ).toContinuousLinearMap
  have h : ContDiffOn ℝ ∞ (fun x => (A x).restrictScalars ℝ) s :=
    R.contDiff.comp_contDiffOn hA
  exact h.clm_apply hf

private theorem first_order_preserves_germs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : Coord4) (mul : Coord4 → V → V) {x : Coord4} {f g : Coord4 → V}
    (h : f =ᶠ[𝓝 x] g) :
    (fun t => fderiv ℝ f t v + mul t (f t)) =ᶠ[𝓝 x]
      (fun t => fderiv ℝ g t v + mul t (g t)) := by
  filter_upwards [eventually_eventually_nhds.2 h] with t ht
  have ht' : f =ᶠ[𝓝 t] g := ht
  rw [ht'.fderiv_eq, ht'.eq_of_nhds]

private def read_columns {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a : ι → V) : V →ₗ[ℂ] EuclideanSpace ℂ ι :=
  (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi (fun i => (innerSL ℂ (a i)).toLinearMap))

private theorem map_real_smul {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℂ U] [IsScalarTower ℝ ℂ U]
    [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
    (L : U →ₗ[ℂ] V) (r : ℝ) (x : U) : L (r • x) = r • L x :=
  (L.restrictScalars ℝ).map_smul r x

private theorem read_covariant_trace
    {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℂ U] [IsScalarTower ℝ ℂ U]
    [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
    (R : U →ₗ[ℂ] V) (g : Fin 4 → Fin 4 → ℝ) (lc : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (sec : Fin 4 → Fin 4 → U) (fst : Fin 4 → U)
    (sec' : Fin 4 → Fin 4 → V) (fst' : Fin 4 → V)
    (hS : ∀ i j, R (sec i j) = sec' i j) (hF : ∀ k, R (fst k) = fst' k) :
    R (∑ i : Fin 4, ∑ j : Fin 4, g i j • (sec i j - ∑ k : Fin 4, lc k i j • fst k)) =
      ∑ i : Fin 4, ∑ j : Fin 4, g i j • (sec' i j - ∑ k : Fin 4, lc k i j • fst' k) := by
  simp only [map_sum, map_sub, map_real_smul, hS, hF]

private theorem paired_negative_trace_readback
    {C F : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (D T : F) (R : WithLp 2 (C × C)) (a b : C)
    (hD : Xi.symm D = WithLp.toLp 2 (a,b))
    (ha : a = -(WithLp.ofLp (Xi.symm T)).1 + (WithLp.ofLp R).1)
    (hb : b = -(WithLp.ofLp (Xi.symm T)).2 + (WithLp.ofLp R).2) :
    D = -T + Xi R := by
  have hPair : WithLp.toLp 2 (a,b) = -Xi.symm T + R := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext ha hb
  have h := congrArg Xi (hD.trans hPair)
  simpa only [map_add, map_neg, Xi.apply_symm_apply] using h

private theorem add_trace_cancel {F : Type*} [AddCommGroup F]
    (tr pot actual : F) (h : actual = -tr + pot) : actual + tr = pot := by
  rw [h]
  abel

run_cmd recordBoundary "FIRST_SLOT_AND_LINEAR_CHIRAL_READBACK"

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.tacticAnalysis.introMerge false in
set_option maxHeartbeats 6500000 in
theorem same_physical_normal_dirac_square_has_its_literal_local_potential :
    let S4 := S4StereographicMetric.S4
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
    ∀ (q : S4) (c : Bool),
    let Uplus := S4LocalTwistedCharts.plusBase E q q
    let Uminus := S4LocalTwistedCharts.minusBase E q q
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Yvec := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (a : S4StereographicMetric.S4) =>
      ((S4LocalTwistedCharts.plusChart q).symmL ℂ a (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q j.2 a)
    let cm := fun (j : B) (a : S4StereographicMetric.S4) =>
      ((S4LocalTwistedCharts.minusChart q).symmL ℂ a (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q j.2 a)
    let coordP := fun (q : S4StereographicMetric.S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4StereographicMetric.S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Yvec i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Yvec i x))
    let invP := fun (q : S4StereographicMetric.S4) (v : C) => ∑ j : B, v j • cp j q
    let invM := fun (q : S4StereographicMetric.S4) (v : C) => ∑ j : B, v j • cm j q
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) → (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Yvec i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Yvec i x) (cm j (p x))))) →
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
      ∀ (y₀ : E4) (r R : ℝ), 0 < r → r < Real.pi / 2 →
      let F₈ := EuclideanSpace ℂ (Fin 8)
      let M₈ := F₈ →L[ℂ] F₈
      let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
        (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)))
      let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
        (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx)
      let Xiₗ := Xi.toContinuousLinearEquiv.toContinuousLinearMap
      let Xiᵢ := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let Z := E4 × E4
      let normRead := fun (y x : E4) => (conformalFactor y)⁻¹ • ambientDerivative c y x
      let normalValue := fun (z : Z) =>
        Real.cos ‖z.1‖ • (p z.2 : E5) + Real.sinc ‖z.1‖ • normRead z.2 z.1
      let physicalRead := fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q
        else RoundS4CyclicGeometry.chartZeroOPH q
      let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
      let aVol := fun x : E4 => (Real.sqrt (J x))⁻¹
      let δ := fun x : E4 => (2 * J x)⁻¹ * fderiv ℝ J x x
      let φ := fun (w : Z) => (InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5)) ^ 2 / 4
      ∀ (N : Z → S4),
      (∀ z : Z, (N z : E5) = normalValue z) →
      let Ba := Metric.ball (0 : E4) r
      let Y := Metric.ball y₀ R
      let Ω := Ba ×ˢ Y
      let F := fun z : Z => physicalRead (N z)
      let S := fun z : Z => (F z, z.2)
      let V := S '' Ω
      IsOpen V → V ⊆ O ×ˢ O → ContDiffOn ℝ ∞ F Ω →
      (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ p (F z) = N z ∧ φ (S z) = ‖z.1‖ ^ 2 / 4) →
      ∀ (Linv : Z → Z) (Γ : Fin 4 → Z → M₈) (Pnorm : (Z → M₈) → Z → M₈),
      ContDiffOn ℝ ∞ Linv V →
      (∀ z ∈ Ω, Linv (S z) = z) →
      (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) →
      (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) →
      (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : Pair,
        let v := WithLp.ofLp u
        let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4))
        Γ i z (Xi u) = Xi (WithLp.toLp 2
          (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
           ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z))))) →
      (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ (Pnorm Q) Ω) →
      let kernel := fun (Q : Z → M₈) (w : Z) =>
        (G w.1).comp (Xiᵢ.comp ((Q (Linv w)).comp (Xiₗ.comp (H w.2))))
      (∀ (Q : Z → M₈), ContDiffOn ℝ ∞ Q Ω → ∀ w ∈ V, ∀ v : Famb,
        let column := fun x : E4 => kernel Q (x, w.2) v
        Dp (Dp column) w.1 = kernel (Pnorm Q) w v) →
      ∀ Psharp : (Z → M₈) → Z → M₈,
      (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → EqOn (Psharp Q) (Pnorm Q) Ω) →
      let bN := S4StereographicMetric.basis
      let nD := fun (i : Fin 4) (z : Z) =>
        fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (bN i)
      let metricN := fun (z : Z) (i j : Fin 4) => inner ℝ (nD i z) (nD j z)
      let gramN : Z → Matrix (Fin 4) (Fin 4) ℝ := metricN
      let giN := fun (i j : Fin 4) (z : Z) =>
        (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gramN z)) i j
      let dR := fun (i : Fin 4) (f : Z → ℝ) (z : Z) =>
        fderiv ℝ f z (bN i, (0 : E4))
      let lcN := fun (k i j : Fin 4) (z : Z) => (1 / 2 : ℝ) * ∑ l : Fin 4,
        giN k l z * (dR i (fun w => metricN w j l) z +
          dR j (fun w => metricN w i l) z - dR l (fun w => metricN w i j) z)
      let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (nD i z)
      let eGauge := S4LocalTwistedCharts.fundamentalChart E q
      let Mat2 := Matrix (Fin 2) (Fin 2) ℂ
      let γG := fun (i : Fin 4) (z : Z) =>
        S4FundamentalConnectionCoordinates.fundamentalGamma E A q (N z) (tN i z)
      let dG := fun (i : Fin 4) (f : Z → Mat2) (z : Z) =>
        fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 (bN i)
      let FG := fun (i j : Fin 4) (z : Z) =>
        dG i (γG j) z - dG j (γG i) z + γG i z * γG j z - γG j z * γG i z
      let pullGauge := fun (z : Z) (M : Mat2) =>
        (eGauge.symmL ℂ (N z)).toLinearMap.comp
          ((S4NativeSpinBundles.matrixActionComplex M).toLinearMap.comp
            (eGauge.continuousLinearMapAt ℂ (N z)).toLinearMap)
      let curvP := fun (z : Z) (i k j l : Fin 4) (u : C) =>
        coordP (N z) (S4TwistedClifford.twistedCliffordMinus E (N z) (tN i z)
          (S4TwistedClifford.twistedCliffordPlus E (N z) (tN j z)
            (TensorProduct.map LinearMap.id (pullGauge z (FG k l z)) (invP (N z) u))))
      let curvM := fun (z : Z) (i k j l : Fin 4) (u : C) =>
        coordM (N z) (S4TwistedClifford.twistedCliffordPlus E (N z) (tN i z)
          (S4TwistedClifford.twistedCliffordMinus E (N z) (tN j z)
            (TensorProduct.map LinearMap.id (pullGauge z (FG k l z)) (invM (N z) u))))
      let nabla := fun (i : Fin 4) (f : Z → M₈) (z : Z) =>
        fderiv ℝ f z (bN i, (0 : E4)) + Γ i z * f z
      ∃ Vpot : Z → M₈,
        ContDiffOn ℝ ∞ Vpot Ω ∧
        (∀ z ∈ Ω, ∀ u : Pair,
          let v := WithLp.ofLp u
          Vpot z (Xi u) = Xi (WithLp.toLp 2
            ((3 : ℂ) • v.1 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
              (giN i k z * giN j l z) • curvP z i k j l v.1,
             (3 : ℂ) • v.2 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
              (giN i k z * giN j l z) • curvM z i k j l v.2))) ∧
        ∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → ∀ z ∈ Ω,
          Psharp Q z = -(∑ i : Fin 4, ∑ j : Fin 4, giN i j z •
            (nabla i (nabla j Q) z - ∑ k : Fin 4, lcN k i j z • nabla k Q z)) + Vpot z * Q z
:= by
  classical
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeib hHerm VP VM n Camb Famb IP IM JP JM XiAmb P hJP hJM hBlock
    hIPSmooth hIMSmooth hJPSmooth hJMSmooth q c Uplus Uminus p O B C CM Pair Yvec gInv cp cm
    coordP coordM DP DM γP γM invP invM Ac Bc hAc hBc hAcValues hBcValues G Hloc hG hH hHG
    hGH hGValues hHValues act Dloc Dp readP readM Dnat y₀ r R₀ hr hrHalf
    F8 M8 idx Xi8 XiL XiI Z normRead normalValue physicalRead Jv aVol δ φ N hN Ba Y Ω F S V
    hVOpen hVSubset hFSmooth hPhysicalChart Linv Γ Pnorm hLinv hLinvForward hLinvBackward
    hΓ hΓValues hPnorm kernel hSquarePhysical Psharp hAgree
    bN nD metricN gramN giN dR lcN tN eGauge Mat2 γG dG FG pullGauge curvP curvM nabla
  have hChart (z : Z) (hz : z ∈ Ω) : F z ∈ O ∧ p (F z) = N z :=
    ⟨(hPhysicalChart z hz).1, (hPhysicalChart z hz).2.2.1⟩
  have hOpen : IsOpen Ω := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hJets :=
    S4SameJointNormalMetricAndRadialVolumeJet.the_same_joint_normal_gram_christoffel_and_density_have_the_exact_radial_jets
      c r hr hrHalf O Y Metric.isOpen_ball N F hN hFSmooth hChart
  have hMetricSmooth (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => metricN z i j) Ω :=
    (hJets.2.2.2.1 i j).1
  have hInverseSmooth (i j : Fin 4) : ContDiffOn ℝ ∞ (giN i j) Ω :=
    (hJets.2.2.2.1 i j).2
  have hLcSmooth (k i j : Fin 4) : ContDiffOn ℝ ∞ (lcN k i j) Ω := hJets.2.2.2.2.1 k i j
  let trace (Q : Z → M8) (z : Z) :=
    ∑ i : Fin 4, ∑ j : Fin 4, giN i j z •
      (nabla i (nabla j Q) z - ∑ k : Fin 4, lcN k i j z • nabla k Q z)
  have hNablaSmooth (i : Fin 4) (Q : Z → M8) (hQ : ContDiffOn ℝ ∞ Q Ω) :
      ContDiffOn ℝ ∞ (nabla i Q) Ω :=
    (direction_smooth hOpen hQ (bN i, (0 : E4))).add ((hΓ i).mul hQ)
  have hTraceSmooth (Q : Z → M8) (hQ : ContDiffOn ℝ ∞ Q Ω) :
      ContDiffOn ℝ ∞ (trace Q) Ω := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    apply (hInverseSmooth i j).smul
    apply (hNablaSmooth i _ (hNablaSmooth j Q hQ)).sub
    exact ContDiffOn.sum fun k _ => (hLcSmooth k i j).smul (hNablaSmooth k Q hQ)
  let potentialValue (z : Z) (u : Pair) : Pair :=
    let v := WithLp.ofLp u
    WithLp.toLp 2
      ((3 : ℂ) • v.1 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (giN i k z * giN j l z) • curvP z i k j l v.1,
       (3 : ℂ) • v.2 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (giN i k z * giN j l z) • curvM z i k j l v.2)
  let rP : F8 →L[ℂ] C := (WithLp.fstL 2 ℂ C C).comp XiI
  let rM : F8 →L[ℂ] C := (WithLp.sndL 2 ℂ C C).comp XiI
  have hGermRule :=
    S4SameProjectedDiracOnPhysicalChartGerms.the_same_projected_dirac_square_reads_the_actual_physical_smooth_germ
      E A hA hLeib hHerm n IP IM JP JM XiAmb P hJP hJM hBlock hIPSmooth hIMSmooth
      hJPSmooth hJMSmooth q q c Ac Bc hAc hBc hAcValues hBcValues G Hloc hG hH hHG hGH hGValues hHValues
  have hSlice :=
    S4SamePhysicalNormalCapSliceFields.the_same_joint_normal_inverse_supplies_the_concrete_slice_fields
      c r hr hrHalf O Y Metric.isOpen_ball N hN hVOpen hFSmooth hChart Linv hLinv
      hLinvForward hLinvBackward
  run_tac do liftM (recordBoundary "EXACT_B715_JOINT_GRAM_AND_B711_SAME_SLICE_INTERFACES")
  have hFormulaComponents (Q : Z → M8) (hQ : ContDiffOn ℝ ∞ Q Ω)
      (x y : E4) (hx : x ∈ Ba) (hy : y ∈ Y) (ξ : F8) :
      let z : Z := (x,y)
      let operatorValue : F8 := Pnorm Q z ξ
      let traceValue : F8 := trace Q z ξ
      let potentialColumn : Pair := potentialValue z (Xi8.symm (Q z ξ))
      operatorValue = -traceValue + Xi8 potentialColumn := by
    intro z operatorValue traceValue potentialColumn
    have hz : z ∈ Ω := ⟨hx,hy⟩
    let Fn : E4 → E4 := fun s => F (s,y)
    let Nn : E4 → S4 := fun s => N (s,y)
    have hPhys (s : E4) (hs : s ∈ Ba) : p (Fn s) = Nn s := (hChart (s,y) ⟨hs,hy⟩).2
    have hpO : F z ∈ O := (hChart z hz).1
    have hpLeft : Nn x ∈ Uplus := by
      rw [← hPhys x hx]
      exact hpO.1
    have hpRight : Nn x ∈ Uminus := by
      rw [← hPhys x hx]
      exact hpO.2
    have hpGauge : Nn x ∈ eGauge.baseSet := hpLeft.2
    obtain ⟨_, _, _, _, hFn, hFnMap, hdFn, hFields⟩ := hSlice y hy
    obtain ⟨hr₀, hr₀r, hx₀, W, hW, hWambient, hWval, hLC, hBracket⟩ := hFields x hx
    let r₀ := (‖x‖ + r) / 2
    let B₀ := Metric.ball (0 : E4) r₀
    have hB₀Ba : B₀ ⊆ Ba := Metric.ball_subset_ball hr₀r.le
    obtain ⟨⟨eN, heN⟩, _⟩ :=
      S4SamePhysicalNormalCapReadback.the_same_native_normal_coordinates_supply_the_exact_spherical_cap_and_chart_range
        c r hr hrHalf O Y N F hN hChart y hy
    have hNn (s : E4) : (Nn s : E5) =
        Real.cos ‖s‖ • (p y : E5) + Real.sinc ‖s‖ • ((eN s : (ℝ ∙ (p y : E5))ᗮ) : E5) := by
      rw [heN s]
      exact hN (s,y)
    have hNnSM : ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ Nn Ba :=
      ((sphereMap_smooth c ∞).comp_contMDiffOn hFn.contMDiffOn).congr (fun s hs => (hPhys s hs).symm)
    have hNm (s : E4) (hs : s ∈ Ba) (i : Fin 4) :
        mfderiv 𝓘(ℝ,E4) (𝓡 4) Nn s (bN i) = tN i (s,y) :=
      ((S4SameNormalProjectedConnectionTrace.the_actual_normal_chart_has_the_same_projected_levi_civita_connection_and_trace.{0}
        (p y) eN Nn hNn r hr hrHalf).2.1 s hs i).1
    have hFieldsValue (s : E4) (hs : s ∈ B₀) (i : Fin 4) :
        W i (Nn s) = tN i (s,y) := hWval s hs i
    let Wsm (i : Fin 4) : S4NativeGlobalCurvature.SmoothField := ⟨W i, hW i⟩
    have hMapsGauge : Set.MapsTo Nn B₀ eGauge.baseSet := by
      intro s hs
      rw [← hPhys s (hB₀Ba hs)]
      exact ((hFnMap (hB₀Ba hs)).1).2
    have hCartan :=
      S4SameFundamentalCurvatureInNormalCoordinates.the_original_fundamental_cartan_curvature_pulls_back_in_the_actual_normal_fields
        E A hA q B₀ Metric.isOpen_ball Nn (hNnSM.mono hB₀Ba) hMapsGauge Wsm
        (fun s hs i => (hFieldsValue s hs i).trans (hNm s (hB₀Ba hs) i).symm) hBracket
    let Vleft : Set E4 := {s | (s,y) ∈ V}
    have hsmap : ContDiff ℝ ∞ (fun s : E4 => (s,y)) := contDiff_id.prodMk contDiff_const
    have hVleftOpen : IsOpen Vleft := hVOpen.preimage hsmap.continuous
    let v : Famb := G y (XiI ξ)
    have hyO : y ∈ O := (hPhysicalChart z hz).2.1
    have hColumn (R : Z → M8) (s : E4) (hs : s ∈ Ba) :
        kernel R (Fn s,y) v = G (Fn s) (XiI (R (s,y) ξ)) := by
      change G (Fn s) (XiI (R (Linv (S (s,y))) (XiL (Hloc y (G y (XiI ξ)))))) = _
      rw [hLinvForward (s,y) ⟨hs,hy⟩, hHG y hyO]
      change G (Fn s) (XiI (R (s,y) (Xi8 (Xi8.symm ξ)))) = _
      rw [Xi8.apply_symm_apply]
    let physicalPair : E4 × E4 := (F z,y)
    let column : E4 → Famb := fun s => kernel Q (s,physicalPair.2) v
    run_tac do liftM (recordBoundary "PERF_BEFORE_hColumnSM")
    have hColumnSM : ContDiffOn ℝ ∞ column Vleft := by
      have hInv : ContDiffOn ℝ ∞ (fun s : E4 => Linv (s,y)) Vleft :=
        hLinv.comp hsmap.contDiffOn (fun _ h => h)
      have hArg : Set.MapsTo (fun s : E4 => Linv (s,y)) Vleft Ω :=
        fun s hs => (hLinvBackward (s,y) hs).1
      let ev : M8 →L[ℝ] F8 :=
        (ContinuousLinearMap.apply ℂ F8 (XiL (Hloc y v))).restrictScalars ℝ
      have hQval : ContDiffOn ℝ ∞ (fun s : E4 => Q (Linv (s,y)) (XiL (Hloc y v))) Vleft :=
        ev.contDiff.comp_contDiffOn (hQ.comp hInv hArg)
      have hGOn : ContDiffOn ℝ ∞ G Vleft :=
        hG.mono (fun s hs => (hVSubset (show (s,y) ∈ V from hs)).1)
      have hPair : ContDiffOn ℝ ∞ (fun s : E4 => XiI (Q (Linv (s,y)) (XiL (Hloc y v)))) Vleft :=
        (XiI.restrictScalars ℝ).contDiff.comp_contDiffOn hQval
      change ContDiffOn ℝ ∞ (fun s : E4 => G s (XiI (Q (Linv (s,y)) (XiL (Hloc y v))))) Vleft
      exact complex_apply_smooth_on hGOn hPair
    have hw : S z ∈ V := ⟨z,hz,rfl⟩
    obtain ⟨fGlob, hGlob, hGerm, _, _, hGermSq⟩ :=
      hGermRule Vleft hVleftOpen column hColumnSM (F z) hpO hw
    run_tac do liftM (recordBoundary "PERF_BEFORE_hRealSq")
    let localSquareValue : Famb := Dp (Dp column) physicalPair.1
    let normalSquareValue : Famb := kernel (Pnorm Q) physicalPair v
    have hNativeToLocal : Dnat (Dnat fGlob) (p (F z)) = localSquareValue := hGermSq
    run_tac do liftM (recordBoundary "PERF_NATIVE_GERM_NORMALIZED")
    have hw' : physicalPair ∈ V := hw
    have hLocalToNormal : localSquareValue = normalSquareValue :=
      hSquarePhysical Q hQ physicalPair hw' v
    run_tac do liftM (recordBoundary "PERF_LOCAL_SQUARE_NORMALIZED")
    have hNormalToReadout : normalSquareValue = G (F z) (XiI (Pnorm Q z ξ)) :=
      hColumn (Pnorm Q) x hx
    have hRealSq : Dnat (Dnat fGlob) (p (F z)) = G (F z) (XiI (Pnorm Q z ξ)) :=
      hNativeToLocal.trans (hLocalToNormal.trans hNormalToReadout)
    have hFnAt : ContinuousAt Fn x := ((hFn x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).continuousAt
    run_tac do liftM (recordBoundary "PERF_BEFORE_hFF")
    have hFF : (fun s => fGlob (Nn s)) =ᶠ[𝓝 x] (fun s => G (Fn s) (XiI (Q (s,y) ξ))) := by
      filter_upwards [hGerm.comp_tendsto hFnAt, Metric.isOpen_ball.mem_nhds hx] with s he hs
      rw [← hPhys s hs]
      exact he.trans (hColumn Q s hs)
    let σP := readP fGlob
    let σM := readM fGlob
    let input := XiAmb.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    let inputP := (WithLp.fstL 2 ℝ Camb Camb).comp input
    let inputM := (WithLp.sndL 2 ℝ Camb Camb).comp input
    run_tac do liftM (recordBoundary "PERF_BEFORE_hσP")
    have hσP : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σP p)) :=
      hJPSmooth.comp (contMDiff_id.prodMk (inputP.contDiff.contMDiff.comp hGlob))
    run_tac do liftM (recordBoundary "PERF_BEFORE_hσM")
    have hσM : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σM p)) :=
      hJMSmooth.comp (contMDiff_id.prodMk (inputM.contDiff.contMDiff.comp hGlob))
    run_tac do liftM (recordBoundary "PERF_BEFORE_hσValues")
    have hσValues : ∀ᶠ s in 𝓝 x, σP (Nn s) = invP (Nn s) (rP (Q (s,y) ξ)) ∧
        σM (Nn s) = invM (Nn s) (rM (Q (s,y) ξ)) := by
      filter_upwards [hFF, Metric.isOpen_ball.mem_nhds hx] with s hs hb
      let α := rP (Q (s,y) ξ)
      let β := rM (Q (s,y) ξ)
      have hv := hGValues (Fn s) (hFnMap hb) α β
      change fGlob (Nn s) = G (Fn s) (WithLp.toLp 2 (α, β)) at hs
      have hv' : G (Fn s) (WithLp.toLp 2 (α, β)) =
          XiAmb (WithLp.toLp 2 (IP (Nn s) (invP (Nn s) α), IM (Nn s) (invM (Nn s) β))) :=
        hv.trans (congrArg (fun a : S4 =>
          XiAmb (WithLp.toLp 2 (IP a (invP a α), IM a (invM a β)))) (hPhys s hb))
      rw [hv'] at hs
      constructor
      · change JP (Nn s) (WithLp.ofLp (XiAmb.symm (fGlob (Nn s)))).1 = _
        rw [hs, XiAmb.symm_apply_apply]
        exact hJP _ _
      · change JM (Nn s) (WithLp.ofLp (XiAmb.symm (fGlob (Nn s)))).2 = _
        rw [hs, XiAmb.symm_apply_apply]
        exact hJM _ _
    run_tac do liftM (recordBoundary "PERF_BEFORE_hReads")
    have hReads : ∀ᶠ s in 𝓝 x, coordP (Nn s) (σP (Nn s)) = rP (Q (s,y) ξ) ∧
        coordM (Nn s) (σM (Nn s)) = rM (Q (s,y) ξ) := by
      filter_upwards [hFF, Metric.isOpen_ball.mem_nhds hx] with s hs hb
      have h := congrArg (Hloc (Fn s)) hs
      rw [hHG (Fn s) (hFnMap hb)] at h
      let w := WithLp.ofLp (XiAmb.symm (fGlob (Nn s)))
      have hL := hHValues (Fn s) (hFnMap hb) w.1 w.2
      have hwValue : XiAmb (WithLp.toLp 2 (w.1,w.2)) = fGlob (Nn s) :=
        XiAmb.apply_symm_apply _
      rw [hwValue] at hL
      have hL' : Hloc (Fn s) (fGlob (Nn s)) =
          WithLp.toLp 2 (coordP (Nn s) (JP (Nn s) w.1), coordM (Nn s) (JM (Nn s) w.2)) :=
        hL.trans (congrArg (fun a : S4 =>
          (WithLp.toLp 2 (coordP a (JP a w.1), coordM a (JM a w.2)) : Pair)) (hPhys s hb))
      rw [hL'] at h
      exact ⟨congrArg (fun p : Pair => (WithLp.ofLp p).1) h,
        congrArg (fun p : Pair => (WithLp.ofLp p).2) h⟩
    run_tac do liftM (recordBoundary "ONE_ACTUAL_B713_KERNEL_COLUMN_WITH_BOTH_ENDPOINT_READBACKS")

    let readChartP (sectionP : (a : S4) → VP a) (s : E4) : C :=
      coordP (p (Fn s)) (sectionP (p (Fn s)))
    let readChartM (sectionM : (a : S4) → VM a) (s : E4) : C :=
      coordM (p (Fn s)) (sectionM (p (Fn s)))
    let fP : E4 → C := readChartP σP
    let fM : E4 → C := readChartM σM
    let chartTangent (s : E4) (i : Fin 4) : E4 :=
      nativeTangent c (Fn s) (fderiv ℝ Fn s (bN i))
    let mulP (i : Fin 4) (s : E4) (u : C) : C :=
      ∑ k : Fin 4, (fderiv ℝ Fn s (bN i)) k • (∑ j : B, u j • γP k j (Fn s))
    let mulM (i : Fin 4) (s : E4) (u : C) : C :=
      ∑ k : Fin 4, (fderiv ℝ Fn s (bN i)) k • (∑ j : B, u j • γM k j (Fn s))
    let covP (i : Fin 4) (f : E4 → C) (s : E4) := fderiv ℝ f s (bN i) + mulP i s (f s)
    let covM (i : Fin 4) (f : E4 → C) (s : E4) := fderiv ℝ f s (bN i) + mulM i s (f s)
    have hLawP :=
      S4SameUnitaryCovariantDerivativesInNormalCoordinates.the_same_plus_covariant_derivatives_pull_back_to_the_normal_columns
        E A hA hLeib hHerm q q c B₀ Metric.isOpen_ball Fn
        (fun t ht => (hFnMap (hB₀Ba ht)).1) (hFn.mono hB₀Ba)
    have hFirstLawP (τ : (a : S4) → VP a)
        (hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun a : S4 => Bundle.TotalSpace.mk' TensorModel a (τ a)))
        (s : E4) (hs : s ∈ B₀) (j : Fin 4) :
        coordP (p (Fn s)) (DP τ (p (Fn s)) (chartTangent s j)) =
          covP j (readChartP τ) s :=
      (hLawP.2 τ hτ).2.1 s hs j
    have hLawM :=
      S4SameUnitaryCovariantDerivativesInNormalCoordinates.the_same_minus_covariant_derivatives_pull_back_to_the_normal_columns
        E A hA hLeib hHerm q q c B₀ Metric.isOpen_ball Fn
        (fun t ht => (hFnMap (hB₀Ba ht)).2) (hFn.mono hB₀Ba)
    have hFirstLawM (τ : (a : S4) → VM a)
        (hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun a : S4 => Bundle.TotalSpace.mk' TensorModel a (τ a)))
        (s : E4) (hs : s ∈ B₀) (j : Fin 4) :
        coordM (p (Fn s)) (DM τ (p (Fn s)) (chartTangent s j)) =
          covM j (readChartM τ) s :=
      (hLawM.2 τ hτ).2.1 s hs j
    have hField (s : E4) (hs : s ∈ B₀) (j : Fin 4) :
        nativeTangent c (Fn s) (fderiv ℝ Fn s (bN j)) = tN j (s,y) := by
      have hNear : (fun t : E4 => p (Fn t)) =ᶠ[𝓝 s] Nn :=
        (Metric.isOpen_ball.eventually_mem (hB₀Ba hs)).mono hPhys
      have hd := hNear.mfderiv_eq (I := 𝓘(ℝ, E4)) (I' := 𝓡 4)
      have h := congrArg (fun L : E4 →L[ℝ] E4 => L (bN j)) hd
      have hd' : mfderiv 𝓘(ℝ,E4) (𝓡 4) (fun t => p (Fn t)) s (bN j) =
          mfderiv 𝓘(ℝ,E4) (𝓡 4) Nn s (bN j) := h
      exact (hLawP.1 s hs j).symm.trans (hd'.trans (hNm s (hB₀Ba hs) j))
    have hWphysical (s : E4) (hs : s ∈ B₀) (j : Fin 4) :
        W j (p (Fn s)) = nativeTangent c (Fn s) (fderiv ℝ Fn s (bN j)) :=
      (congrArg (fun a : S4 => (W j a : E4)) (hPhys s (hB₀Ba hs))).trans
        ((hFieldsValue s hs j).trans (hField s hs j).symm)
    have hBothFirst (Q' : Z → M8) (hQ' : ContDiffOn ℝ ∞ Q' Ω) (s : E4) (hs : s ∈ Ba) (i : Fin 4) :
        covP i (fun t => rP (Q' (t,y) ξ)) s = rP (nabla i Q' (s,y) ξ) ∧
        covM i (fun t => rM (Q' (t,y) ξ)) s = rM (nabla i Q' (s,y) ξ) := by
      have hd : DifferentiableAt ℝ Q' (s,y) :=
        (hQ'.differentiableOn (by simp) (s,y) ⟨hs,hy⟩).differentiableAt (hOpen.mem_nhds ⟨hs,hy⟩)
      let u := Xi8.symm (Q' (s,y) ξ)
      have hC := hΓValues i (s,y) ⟨hs,hy⟩ u
      dsimp only at hC
      have hU : Xi8 u = Q' (s,y) ξ := Xi8.apply_symm_apply _
      rw [← hdFn s hs (bN i), hU] at hC
      have hP := congrArg rP hC
      have hM := congrArg rM hC
      change rP (Γ i (s,y) (Q' (s,y) ξ)) =
        (WithLp.ofLp (Xi8.symm (Xi8 (WithLp.toLp 2
          (mulP i s (rP (Q' (s,y) ξ)), mulM i s (rM (Q' (s,y) ξ))))))).1 at hP
      change rM (Γ i (s,y) (Q' (s,y) ξ)) =
        (WithLp.ofLp (Xi8.symm (Xi8 (WithLp.toLp 2
          (mulP i s (rP (Q' (s,y) ξ)), mulM i s (rM (Q' (s,y) ξ))))))).2 at hM
      rw [Xi8.symm_apply_apply] at hP hM
      have hP' : rP (Γ i (s,y) (Q' (s,y) ξ)) = mulP i s (rP (Q' (s,y) ξ)) := hP
      have hM' : rM (Γ i (s,y) (Q' (s,y) ξ)) = mulM i s (rM (Q' (s,y) ξ)) := hM
      constructor
      · change fderiv ℝ (fun t => rP (Q' (t,y) ξ)) s (bN i) + _ =
          rP (fderiv ℝ Q' (s,y) (bN i, (0 : E4)) ξ + Γ i (s,y) (Q' (s,y) ξ))
        rw [fderiv_read_column rP Q' s y (bN i) ξ hd, rP.map_add, hP']
      · change fderiv ℝ (fun t => rM (Q' (t,y) ξ)) s (bN i) + _ =
          rM (fderiv ℝ Q' (s,y) (bN i, (0 : E4)) ξ + Γ i (s,y) (Q' (s,y) ξ))
        rw [fderiv_read_column rM Q' s y (bN i) ξ hd, rM.map_add, hM']
    have hMetricDerivative (i j l : Fin 4) :
        fderiv ℝ (fun s : E4 => metricN (s,y) j l) x (bN i) = dR i (fun z => metricN z j l) z :=
      first_slot_derivative (fun z => metricN z j l) x y
        ((hMetricSmooth j l).differentiableOn (by simp) z hz |>.differentiableAt (hOpen.mem_nhds hz)) (bN i)
    let christoffel (k i j : Fin 4) : ℝ := (1 / 2 : ℝ) * ∑ l : Fin 4, giN k l z *
      (fderiv ℝ (fun s : E4 => metricN (s,y) j l) x (bN i) +
       fderiv ℝ (fun s : E4 => metricN (s,y) i l) x (bN j) -
       fderiv ℝ (fun s : E4 => metricN (s,y) i j) x (bN l))
    have hChristoffel (k i j : Fin 4) : christoffel k i j = lcN k i j z := by
      unfold christoffel lcN
      simp only [hMetricDerivative]
    let X (a : Fin 5) : S4NativeGlobalCurvature.SmoothField :=
      ⟨fun p => S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single a (1 : ℝ)),
        S4TwistedDiracSmooth.projected_constant_field_smooth (EuclideanSpace.single a (1 : ℝ))⟩
    obtain ⟨Kcurv, hKcurv, _, _, hContraction⟩ :=
      S4OriginalFundamentalCurvatureNormalCliffordContraction.the_original_fundamental_curvature_and_its_clifford_contraction_use_the_same_normal_columns
        E A hA hLeib q (Nn x) hpGauge
    have hFcurv (k l : Fin 4) : Kcurv (tN k z) (tN l z) = FG k l z := by
      rw [← hFieldsValue x hx₀ k, ← hFieldsValue x hx₀ l]
      have hA := hKcurv (Wsm k) (Wsm l)
      have hB := (hCartan.2 x hx₀ k l).2
      let γn (i : Fin 4) (s : E4) :=
        S4FundamentalConnectionCoordinates.fundamentalGamma E A q (Nn s)
          (mfderiv 𝓘(ℝ,E4) (𝓡 4) Nn s (bN i))
      have hg (i : Fin 4) : γn i =ᶠ[𝓝 x] (fun s : E4 => γG i (s,y)) :=
        (Metric.isOpen_ball.eventually_mem hx).mono
          (fun s hs => congrArg (S4FundamentalConnectionCoordinates.fundamentalGamma E A q (Nn s))
            (hNm s hs i))
      change _ = fderiv ℝ (γn l) x (bN k) - fderiv ℝ (γn k) x (bN l) +
        γn k x * γn l x - γn l x * γn k x at hB
      rw [(hg k).fderiv_eq, (hg l).fderiv_eq, (hg k).eq_of_nhds, (hg l).eq_of_nhds] at hB
      exact hA.trans hB
    let γX (i : Fin 5) (p : S4) := S4FundamentalConnectionCoordinates.fundamentalGamma E A q p (X i p)
    let curv5 (i j : Fin 5) :=
      mvfderiv (𝓡 4) (γX j) (Nn x) (X i (Nn x)) - mvfderiv (𝓡 4) (γX i) (Nn x) (X j (Nn x)) -
      S4FundamentalConnectionCoordinates.fundamentalGamma E A q (Nn x)
        (_root_.VectorField.mlieBracket (𝓡 4) (fun p => X i p) (fun p => X j p) (Nn x)) +
      γX i (Nn x) * γX j (Nn x) - γX j (Nn x) * γX i (Nn x)
    have hProjected (i j : Fin 5) : curv5 i j = Kcurv (X i (Nn x)) (X j (Nn x)) :=
      (hKcurv (X i) (X j)).symm
    have hWSmooth (i : Fin 4) : S4NativeProjectedConnection.FieldMDiffAt (W i) (Nn x) :=
      (hW i).contMDiffAt.mdifferentiableAt (by simp)
    have hWASmooth (i : Fin 4) : MDifferentiableAt (𝓡 4) 𝓘(ℝ,E5)
        (S4NativeProjectedConnection.ambientField (W i)) (Nn x) :=
      (hWambient i).contMDiffAt.mdifferentiableAt (by simp)
    run_tac do liftM (recordBoundary "B714_SAME_CARTAN_AND_EXACT_JOINT_CHRISTOFFEL")

    have hReadP : fP =ᶠ[𝓝 x] (fun t => rP (Q (t,y) ξ)) := by
      filter_upwards [hReads, Metric.isOpen_ball.mem_nhds hx] with s h hs
      change coordP (p (Fn s)) (σP (p (Fn s))) = _
      rw [hPhys s hs]
      exact h.1
    have hFirstGermP (j : Fin 4) :
        covP j fP =ᶠ[𝓝 x] (fun s => rP (nabla j Q (s,y) ξ)) :=
      (first_order_preserves_germs (bN j) (mulP j) hReadP).trans
        ((Metric.isOpen_ball.eventually_mem hx).mono (fun s hs => (hBothFirst Q hQ s hs j).1))
    run_tac do liftM (recordBoundary "PERF_BEFORE_hSingleP")
    have hSingleP (j : Fin 4) :
        coordP (Nn x) (DP σP (Nn x) (tN j z)) = rP (nabla j Q z ξ) := by
      let vj := chartTangent x j
      have hAt : coordP (p (Fn x)) (DP σP (p (Fn x)) vj) = covP j fP x :=
        hFirstLawP σP hσP x hx₀ j
      exact (congrArg (fun v : E4 => coordP (Nn x) (DP σP (Nn x) v))
        (hField x hx₀ j).symm).trans
        ((congrArg (fun a : S4 => coordP a (DP σP a vj)) (hPhys x hx).symm).trans
          (hAt.trans (hFirstGermP j).eq_of_nhds))
    run_tac do liftM (recordBoundary "PERF_BEFORE_hDoubleP")
    have hDoubleP (i j : Fin 4) :
        coordP (Nn x) (DP (fun p => DP σP p (W j p)) (Nn x) (tN i z)) =
          rP (nabla i (nabla j Q) z ξ) := by
      let τ := fun a : S4 => DP σP a (W j a)
      let vi := chartTangent x i
      have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (∞ + 1)
          (fun a : S4 => Bundle.TotalSpace.mk' TensorModel a (σP a)) Set.univ := by
        rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
        exact hσP.contMDiffOn
      have hDσ := S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1
        E A hA hLeib σP hσOn
      have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
          (fun a : S4 => Bundle.TotalSpace.mk' TensorModel a (τ a)) :=
        (contMDiffOn_univ.mp hDσ).clm_bundle_apply (hW j)
      let g := readChartP τ
      have hτGerm : g =ᶠ[𝓝 x] (fun s => rP (nabla j Q (s,y) ξ)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx₀, hFirstGermP j] with s hs he
        let vj := chartTangent s j
        have hAt : coordP (p (Fn s)) (DP σP (p (Fn s)) vj) = covP j fP s :=
          hFirstLawP σP hσP s hs j
        exact (congrArg (fun v : E4 => coordP (p (Fn s)) (DP σP (p (Fn s)) v))
          (hWphysical s hs j)).trans (hAt.trans he)
      have hAt : coordP (p (Fn x)) (DP τ (p (Fn x)) vi) = covP i g x :=
        hFirstLawP τ hτ x hx₀ i
      have hGerm : covP i g x = covP i (fun s => rP (nabla j Q (s,y) ξ)) x :=
        (first_order_preserves_germs (bN i) (mulP i) hτGerm).eq_of_nhds
      calc
        _ = coordP (Nn x) (DP τ (Nn x) vi) :=
          congrArg (fun v : E4 => coordP (Nn x) (DP τ (Nn x) v)) (hField x hx₀ i).symm
        _ = coordP (p (Fn x)) (DP τ (p (Fn x)) vi) :=
          congrArg (fun a : S4 => coordP a (DP τ a vi)) (hPhys x hx).symm
        _ = covP i g x := hAt
        _ = covP i (fun s => rP (nabla j Q (s,y) ξ)) x := hGerm
        _ = _ := (hBothFirst (nabla j Q) (hNablaSmooth j Q hQ) x hx i).1
    obtain ⟨HP, hHessianP, hSquareP⟩ :=
      S4OriginalDiracSquareHasItsNormalCovariantTrace.original_dirac_square_plus_has_its_normal_covariant_trace
        E A hA hLeib σP hσP q (p y) eN Nn hNn r₀ hr₀ (hr₀r.trans hrHalf) x hx₀ hpGauge
    run_tac do liftM (recordBoundary "PERF_BEFORE_hHessValueP")
    have hHessValueP (i j : Fin 4) :
        HP (tN i z) (tN j z) = DP (fun p => DP σP p (W j p)) (Nn x) (tN i z) -
           ∑ k : Fin 4, lcN k i j z • DP σP (Nn x) (tN k z) := by
      have h := hHessianP i j (W i) (W j) (hWSmooth i) (hWSmooth j) (hWASmooth j)
        (hFieldsValue x hx₀ i) (fun t ht => hFieldsValue t ht j)
      change HP (tN i z) (tN j z) =
        DP (fun p => DP σP p (W j p)) (Nn x) (tN i z) -
          ∑ k : Fin 4, christoffel k i j • DP σP (Nn x) (tN k z) at h
      simp only [hChristoffel] at h
      exact h
    let nativeTraceP : VP (Nn x) :=
      ∑ i : Fin 4, ∑ j : Fin 4, giN i j z • HP (tN i z) (tN j z)
    let RP := read_columns (fun j => cp j (Nn x))
    have hTraceP : coordP (Nn x) nativeTraceP = rP (trace Q z ξ) := by
      let ev := ((rP.restrictScalars ℝ).comp
        ((ContinuousLinearMap.apply ℂ F8 ξ).restrictScalars ℝ)).toLinearMap
      have hModel := (read_covariant_trace RP (fun i j => giN i j z) (fun k i j => lcN k i j z)
        (fun i j => DP (fun p => DP σP p (W j p)) (Nn x) (tN i z))
        (fun k => DP σP (Nn x) (tN k z))
        (fun i j => rP (nabla i (nabla j Q) z ξ)) (fun k => rP (nabla k Q z ξ))
        hDoubleP hSingleP)
      change RP nativeTraceP = ev (trace Q z)
      unfold nativeTraceP trace
      simp_rw [hHessValueP]
      rw [hModel]
      simp only [map_sum, map_smul, map_sub, ev] <;> rfl
    let embedP : VP (Nn x) →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model) :=
      TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus (Nn x))).subtype
        (eGauge.continuousLinearMapAt ℂ (Nn x)).toLinearMap
    let GauP (i k j l : Fin 4) : VP (Nn x) :=
      twistedCliffordMinus E (Nn x) (tN i z)
        (twistedCliffordPlus E (Nn x) (tN j z)
          (TensorProduct.map LinearMap.id (pullGauge z (FG k l z)) (σP (Nn x))))
    let nativeGaugeP : VP (Nn x) :=
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (giN i k z * giN j l z) • GauP i k j l
    let cN := S4NativeClifford.nativeClifford (Nn x)
    let actCurvP (v₁ v₂ w₁ w₂ : TangentSpace (𝓡 4) (Nn x)) :=
      TensorProduct.map (Matrix.toEuclideanLin (cN v₁ * cN w₁))
        (S4NativeSpinBundles.matrixActionComplex (Kcurv v₂ w₂)).toLinearMap
        (embedP (σP (Nn x)))
    have hEmbedActionP (i k j l : Fin 4) :
        actCurvP (tN i z) (tN k z) (tN j z) (tN l z) = embedP (GauP i k j l) := by
      unfold actCurvP
      rw [hFcurv]
      exact ((S4ActualChiralGaugeCliffordPotentialInUnitaryColumns.the_same_plus_gauge_clifford_action_is_read_in_its_actual_unitary_columns
        E q q (Nn x) hpLeft (tN i z) (tN j z) (FG k l z)).2.1 (σP (Nn x))).symm
    have hGaugeSumP :
        (∑ i : Fin 5, ∑ j : Fin 5, actCurvP (X i (Nn x)) (X i (Nn x)) (X j (Nn x)) (X j (Nn x))) =
          embedP nativeGaugeP := by
      have h := hContraction (p y) eN Nn hNn r₀ hr₀ (hr₀r.trans hrHalf) x hx₀ rfl (embedP (σP (Nn x)))
      change (∑ i : Fin 5, ∑ j : Fin 5, actCurvP (X i (Nn x)) (X i (Nn x)) (X j (Nn x)) (X j (Nn x))) =
        ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          (giN i k z * giN j l z) • actCurvP (tN i z) (tN k z) (tN j z) (tN l z) at h
      simpa only [nativeGaugeP, map_sum, map_real_smul, hEmbedActionP] using h
    let DDP := S4TwistedDirac.diracMinus E A (S4TwistedDirac.diracPlus E A σP) (Nn x)
    have hNativeP : DDP =
        -nativeTraceP + (3 : ℂ) • σP (Nn x) + (1 / 2 : ℂ) • nativeGaugeP := by
      apply (S4ActualChiralGaugeCliffordPotentialInUnitaryColumns.the_same_plus_gauge_clifford_action_is_read_in_its_actual_unitary_columns
        E q q (Nn x) hpLeft (tN 0 z) (tN 0 z) (0 : Mat2)).1
      have h := hSquareP
      change embedP DDP = -(embedP nativeTraceP) + (3 : ℂ) • embedP (σP (Nn x)) +
        (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
          TensorProduct.map (Matrix.toEuclideanLin (cN (X i (Nn x)) * cN (X j (Nn x))))
            (S4NativeSpinBundles.matrixActionComplex (curv5 i j)).toLinearMap
              (embedP (σP (Nn x))) at h
      simp only [hProjected] at h
      change embedP DDP = _ + (1 / 2 : ℂ) •
        ∑ i : Fin 5, ∑ j : Fin 5, actCurvP (X i (Nn x)) (X i (Nn x)) (X j (Nn x)) (X j (Nn x)) at h
      simpa only [hGaugeSumP, map_add, map_neg, map_smul] using h
    have hUnitaryGaugeP (i k j l : Fin 4) :
        coordP (Nn x) (GauP i k j l) = curvP z i k j l (rP (Q z ξ)) := by
      unfold GauP
      rw [hσValues.self_of_nhds.1] <;> rfl
    run_tac do liftM (recordBoundary "PERF_BEFORE_hReadSquareP")
    have hReadSquareP :
        coordP (Nn x) DDP = -(WithLp.ofLp (Xi8.symm (trace Q z ξ))).1 +
          (WithLp.ofLp (potentialValue z (Xi8.symm (Q z ξ)))).1 := by
      change coordP (Nn x) DDP = -rP (trace Q z ξ) + _
      rw [hNativeP]
      change RP (-nativeTraceP + (3 : ℂ) • σP (Nn x) + (1 / 2 : ℂ) • nativeGaugeP) = _
      have htr : RP nativeTraceP = rP (trace Q z ξ) := hTraceP
      have hs : RP (σP (Nn x)) = rP (Q z ξ) := hReads.self_of_nhds.1
      simp only [nativeGaugeP, map_add, map_neg, map_smul, map_sum, map_real_smul, htr, hs]
      have hAct (i k j l : Fin 4) : RP (GauP i k j l) = curvP z i k j l (rP (Q z ξ)) :=
        hUnitaryGaugeP i k j l
      simp only [hAct, potentialValue]
      abel
    run_tac do liftM (recordBoundary "ACTUAL_PLUS_TRACE_CURVATURE_AND_UNITARY_OUTPUT")

    have hReadM : fM =ᶠ[𝓝 x] (fun t => rM (Q (t,y) ξ)) := by
      filter_upwards [hReads, Metric.isOpen_ball.mem_nhds hx] with s h hs
      change coordM (p (Fn s)) (σM (p (Fn s))) = _
      rw [hPhys s hs]
      exact h.2
    have hFirstGermM (j : Fin 4) :
        covM j fM =ᶠ[𝓝 x] (fun s => rM (nabla j Q (s,y) ξ)) :=
      (first_order_preserves_germs (bN j) (mulM j) hReadM).trans
        ((Metric.isOpen_ball.eventually_mem hx).mono (fun s hs => (hBothFirst Q hQ s hs j).2))
    run_tac do liftM (recordBoundary "PERF_BEFORE_hSingleM")
    have hSingleM (j : Fin 4) :
        coordM (Nn x) (DM σM (Nn x) (tN j z)) = rM (nabla j Q z ξ) := by
      let vj := chartTangent x j
      have hAt : coordM (p (Fn x)) (DM σM (p (Fn x)) vj) = covM j fM x :=
        hFirstLawM σM hσM x hx₀ j
      exact (congrArg (fun v : E4 => coordM (Nn x) (DM σM (Nn x) v))
        (hField x hx₀ j).symm).trans
        ((congrArg (fun a : S4 => coordM a (DM σM a vj)) (hPhys x hx).symm).trans
          (hAt.trans (hFirstGermM j).eq_of_nhds))
    run_tac do liftM (recordBoundary "PERF_BEFORE_hDoubleM")
    have hDoubleM (i j : Fin 4) :
        coordM (Nn x) (DM (fun p => DM σM p (W j p)) (Nn x) (tN i z)) =
          rM (nabla i (nabla j Q) z ξ) := by
      let τ := fun a : S4 => DM σM a (W j a)
      let vi := chartTangent x i
      have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) (∞ + 1)
          (fun a : S4 => Bundle.TotalSpace.mk' TensorModel a (σM a)) Set.univ := by
        rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
        exact hσM.contMDiffOn
      have hDσ := S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.2
        E A hA hLeib σM hσOn
      have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
          (fun a : S4 => Bundle.TotalSpace.mk' TensorModel a (τ a)) :=
        (contMDiffOn_univ.mp hDσ).clm_bundle_apply (hW j)
      let g := readChartM τ
      have hτGerm : g =ᶠ[𝓝 x] (fun s => rM (nabla j Q (s,y) ξ)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx₀, hFirstGermM j] with s hs he
        let vj := chartTangent s j
        have hAt : coordM (p (Fn s)) (DM σM (p (Fn s)) vj) = covM j fM s :=
          hFirstLawM σM hσM s hs j
        exact (congrArg (fun v : E4 => coordM (p (Fn s)) (DM σM (p (Fn s)) v))
          (hWphysical s hs j)).trans (hAt.trans he)
      have hAt : coordM (p (Fn x)) (DM τ (p (Fn x)) vi) = covM i g x :=
        hFirstLawM τ hτ x hx₀ i
      have hGerm : covM i g x = covM i (fun s => rM (nabla j Q (s,y) ξ)) x :=
        (first_order_preserves_germs (bN i) (mulM i) hτGerm).eq_of_nhds
      calc
        _ = coordM (Nn x) (DM τ (Nn x) vi) :=
          congrArg (fun v : E4 => coordM (Nn x) (DM τ (Nn x) v)) (hField x hx₀ i).symm
        _ = coordM (p (Fn x)) (DM τ (p (Fn x)) vi) :=
          congrArg (fun a : S4 => coordM a (DM τ a vi)) (hPhys x hx).symm
        _ = covM i g x := hAt
        _ = covM i (fun s => rM (nabla j Q (s,y) ξ)) x := hGerm
        _ = _ := (hBothFirst (nabla j Q) (hNablaSmooth j Q hQ) x hx i).2
    obtain ⟨HM, hHessianM, hSquareM⟩ :=
      S4OriginalDiracSquareHasItsNormalCovariantTrace.original_dirac_square_minus_has_its_normal_covariant_trace
        E A hA hLeib σM hσM q (p y) eN Nn hNn r₀ hr₀ (hr₀r.trans hrHalf) x hx₀ hpGauge
    run_tac do liftM (recordBoundary "PERF_BEFORE_hHessValueM")
    have hHessValueM (i j : Fin 4) :
        HM (tN i z) (tN j z) = DM (fun p => DM σM p (W j p)) (Nn x) (tN i z) -
           ∑ k : Fin 4, lcN k i j z • DM σM (Nn x) (tN k z) := by
      have h := hHessianM i j (W i) (W j) (hWSmooth i) (hWSmooth j) (hWASmooth j)
        (hFieldsValue x hx₀ i) (fun t ht => hFieldsValue t ht j)
      change HM (tN i z) (tN j z) =
        DM (fun p => DM σM p (W j p)) (Nn x) (tN i z) -
          ∑ k : Fin 4, christoffel k i j • DM σM (Nn x) (tN k z) at h
      simp only [hChristoffel] at h
      exact h
    let nativeTraceM : VM (Nn x) :=
      ∑ i : Fin 4, ∑ j : Fin 4, giN i j z • HM (tN i z) (tN j z)
    let RM := read_columns (fun j => cm j (Nn x))
    have hTraceM : coordM (Nn x) nativeTraceM = rM (trace Q z ξ) := by
      let ev := ((rM.restrictScalars ℝ).comp
        ((ContinuousLinearMap.apply ℂ F8 ξ).restrictScalars ℝ)).toLinearMap
      have hModel := (read_covariant_trace RM (fun i j => giN i j z) (fun k i j => lcN k i j z)
        (fun i j => DM (fun p => DM σM p (W j p)) (Nn x) (tN i z))
        (fun k => DM σM (Nn x) (tN k z))
        (fun i j => rM (nabla i (nabla j Q) z ξ)) (fun k => rM (nabla k Q z ξ))
        hDoubleM hSingleM)
      change RM nativeTraceM = ev (trace Q z)
      unfold nativeTraceM trace
      simp_rw [hHessValueM]
      rw [hModel]
      simp only [map_sum, map_smul, map_sub, ev] <;> rfl
    let embedM : VM (Nn x) →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model) :=
      TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus (Nn x))).subtype
        (eGauge.continuousLinearMapAt ℂ (Nn x)).toLinearMap
    let GauM (i k j l : Fin 4) : VM (Nn x) :=
      twistedCliffordPlus E (Nn x) (tN i z)
        (twistedCliffordMinus E (Nn x) (tN j z)
          (TensorProduct.map LinearMap.id (pullGauge z (FG k l z)) (σM (Nn x))))
    let nativeGaugeM : VM (Nn x) :=
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (giN i k z * giN j l z) • GauM i k j l
    let cN := S4NativeClifford.nativeClifford (Nn x)
    let actCurvM (v₁ v₂ w₁ w₂ : TangentSpace (𝓡 4) (Nn x)) :=
      TensorProduct.map (Matrix.toEuclideanLin (cN v₁ * cN w₁))
        (S4NativeSpinBundles.matrixActionComplex (Kcurv v₂ w₂)).toLinearMap
        (embedM (σM (Nn x)))
    have hEmbedActionM (i k j l : Fin 4) :
        actCurvM (tN i z) (tN k z) (tN j z) (tN l z) = embedM (GauM i k j l) := by
      unfold actCurvM
      rw [hFcurv]
      exact ((S4ActualChiralGaugeCliffordPotentialInUnitaryColumns.the_same_minus_gauge_clifford_action_is_read_in_its_actual_unitary_columns
        E q q (Nn x) hpRight (tN i z) (tN j z) (FG k l z)).2.1 (σM (Nn x))).symm
    have hGaugeSumM :
        (∑ i : Fin 5, ∑ j : Fin 5, actCurvM (X i (Nn x)) (X i (Nn x)) (X j (Nn x)) (X j (Nn x))) =
          embedM nativeGaugeM := by
      have h := hContraction (p y) eN Nn hNn r₀ hr₀ (hr₀r.trans hrHalf) x hx₀ rfl (embedM (σM (Nn x)))
      change (∑ i : Fin 5, ∑ j : Fin 5, actCurvM (X i (Nn x)) (X i (Nn x)) (X j (Nn x)) (X j (Nn x))) =
        ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          (giN i k z * giN j l z) • actCurvM (tN i z) (tN k z) (tN j z) (tN l z) at h
      simpa only [nativeGaugeM, map_sum, map_real_smul, hEmbedActionM] using h
    let DDM := S4TwistedDirac.diracPlus E A (S4TwistedDirac.diracMinus E A σM) (Nn x)
    have hNativeM : DDM =
        -nativeTraceM + (3 : ℂ) • σM (Nn x) + (1 / 2 : ℂ) • nativeGaugeM := by
      apply (S4ActualChiralGaugeCliffordPotentialInUnitaryColumns.the_same_minus_gauge_clifford_action_is_read_in_its_actual_unitary_columns
        E q q (Nn x) hpRight (tN 0 z) (tN 0 z) (0 : Mat2)).1
      have h := hSquareM
      change embedM DDM = -(embedM nativeTraceM) + (3 : ℂ) • embedM (σM (Nn x)) +
        (1 / 2 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5,
          TensorProduct.map (Matrix.toEuclideanLin (cN (X i (Nn x)) * cN (X j (Nn x))))
            (S4NativeSpinBundles.matrixActionComplex (curv5 i j)).toLinearMap
              (embedM (σM (Nn x))) at h
      simp only [hProjected] at h
      change embedM DDM = _ + (1 / 2 : ℂ) •
        ∑ i : Fin 5, ∑ j : Fin 5, actCurvM (X i (Nn x)) (X i (Nn x)) (X j (Nn x)) (X j (Nn x)) at h
      simpa only [hGaugeSumM, map_add, map_neg, map_smul] using h
    have hUnitaryGaugeM (i k j l : Fin 4) :
        coordM (Nn x) (GauM i k j l) = curvM z i k j l (rM (Q z ξ)) := by
      unfold GauM
      rw [hσValues.self_of_nhds.2] <;> rfl
    run_tac do liftM (recordBoundary "PERF_BEFORE_hReadSquareM")
    have hReadSquareM :
        coordM (Nn x) DDM = -(WithLp.ofLp (Xi8.symm (trace Q z ξ))).2 +
          (WithLp.ofLp (potentialValue z (Xi8.symm (Q z ξ)))).2 := by
      change coordM (Nn x) DDM = -rM (trace Q z ξ) + _
      rw [hNativeM]
      change RM (-nativeTraceM + (3 : ℂ) • σM (Nn x) + (1 / 2 : ℂ) • nativeGaugeM) = _
      have htr : RM nativeTraceM = rM (trace Q z ξ) := hTraceM
      have hs : RM (σM (Nn x)) = rM (Q z ξ) := hReads.self_of_nhds.2
      simp only [nativeGaugeM, map_add, map_neg, map_smul, map_sum, map_real_smul, htr, hs]
      have hAct (i k j l : Fin 4) : RM (GauM i k j l) = curvM z i k j l (rM (Q z ξ)) :=
        hUnitaryGaugeM i k j l
      simp only [hAct, potentialValue]
      abel
    run_tac do liftM (recordBoundary "ACTUAL_MINUS_TRACE_CURVATURE_AND_UNITARY_OUTPUT")

    let pack (a : S4) (vP : VP a) (vM : VM a) : Famb :=
      XiAmb (WithLp.toLp 2 (IP a vP, IM a vM))
    have hPackP (a : S4) (vP : VP a) (vM : VM a) :
        JP a (WithLp.ofLp (XiAmb.symm (pack a vP vM))).1 = vP :=
      (congrArg (fun w => JP a (WithLp.ofLp w).1)
        (XiAmb.symm_apply_apply (WithLp.toLp 2 (IP a vP, IM a vM)))).trans (hJP a vP)
    have hPackM (a : S4) (vP : VP a) (vM : VM a) :
        JM a (WithLp.ofLp (XiAmb.symm (pack a vP vM))).2 = vM :=
      (congrArg (fun w => JM a (WithLp.ofLp w).2)
        (XiAmb.symm_apply_apply (WithLp.toLp 2 (IP a vP, IM a vM)))).trans (hJM a vM)
    have hIterReadP : readP (Dnat fGlob) = S4TwistedDirac.diracMinus E A σM :=
      funext fun a => hPackP a (S4TwistedDirac.diracMinus E A σM a) (S4TwistedDirac.diracPlus E A σP a)
    have hIterReadM : readM (Dnat fGlob) = S4TwistedDirac.diracPlus E A σP :=
      funext fun a => hPackM a (S4TwistedDirac.diracMinus E A σM a) (S4TwistedDirac.diracPlus E A σP a)
    let D₂P (a : S4) := S4TwistedDirac.diracMinus E A (S4TwistedDirac.diracPlus E A σP) a
    let D₂M (a : S4) := S4TwistedDirac.diracPlus E A (S4TwistedDirac.diracMinus E A σM) a
    have hP₂ (a : S4) : S4TwistedDirac.diracMinus E A (readM (Dnat fGlob)) a = D₂P a :=
      congrArg (fun f => S4TwistedDirac.diracMinus E A f a) hIterReadM
    have hM₂ (a : S4) : S4TwistedDirac.diracPlus E A (readP (Dnat fGlob)) a = D₂M a :=
      congrArg (fun f => S4TwistedDirac.diracPlus E A f a) hIterReadP
    have hEnd : Dnat (Dnat fGlob) (p (F z)) = pack (Nn x) DDP DDM := by
      let a := p (F z)
      change pack a (S4TwistedDirac.diracMinus E A (readM (Dnat fGlob)) a)
        (S4TwistedDirac.diracPlus E A (readP (Dnat fGlob)) a) = _
      exact (congrArg₂ (pack a) (hP₂ a) (hM₂ a)).trans
        (congrArg (fun p : S4 => pack p (D₂P p) (D₂M p)) (hPhys x hx))
    have hFinalRead : Xi8.symm (Pnorm Q z ξ) =
        WithLp.toLp 2 (coordP (Nn x) DDP, coordM (Nn x) DDM) := by
      change XiI (Pnorm Q z ξ) = _
      let a := F z
      let vP := IP (Nn x) DDP
      let vM := IM (Nn x) DDM
      have hPack : Hloc a (pack (Nn x) DDP DDM) =
          WithLp.toLp 2 (coordP (p a) (JP (p a) vP), coordM (p a) (JM (p a) vM)) :=
        hHValues a hpO vP vM
      have hPoint := congrArg (fun p : S4 =>
        (WithLp.toLp 2 (coordP p (JP p vP), coordM p (JM p vM)) : Pair)) (hPhys x hx)
      have hComponents :
          (WithLp.toLp 2 (coordP (Nn x) (JP (Nn x) vP), coordM (Nn x) (JM (Nn x) vM)) : Pair) =
            WithLp.toLp 2 (coordP (Nn x) DDP, coordM (Nn x) DDM) :=
        congrArg₂ (fun v w => (WithLp.toLp 2 (v,w) : Pair))
          (congrArg (coordP (Nn x)) (hJP (Nn x) DDP))
          (congrArg (coordM (Nn x)) (hJM (Nn x) DDM))
      calc
        XiI (Pnorm Q z ξ) = Hloc a (G a (XiI (Pnorm Q z ξ))) :=
          (hHG a hpO _).symm
        _ = Hloc a (pack (Nn x) DDP DDM) :=
          congrArg (Hloc a) (hRealSq.symm.trans hEnd)
        _ = _ := hPack.trans (hPoint.trans hComponents)
    run_tac do liftM (recordBoundary "BOTH_CHIRAL_COLUMNS_IN_THE_SAME_NATIVE_PAIR")
    let plusValue : C := coordP (Nn x) DDP
    let minusValue : C := coordM (Nn x) DDM
    have hd : Xi8.symm operatorValue = WithLp.toLp 2 (plusValue, minusValue) := hFinalRead
    have hp : plusValue = -(WithLp.ofLp (Xi8.symm traceValue)).1 + (WithLp.ofLp potentialColumn).1 :=
      hReadSquareP
    have hm : minusValue = -(WithLp.ofLp (Xi8.symm traceValue)).2 + (WithLp.ofLp potentialColumn).2 :=
      hReadSquareM
    run_tac do liftM (recordBoundary "CHIRAL_OUTPUTS_LITERAL_COMPLEX_PRODUCT")
    have joined : operatorValue = -traceValue + Xi8 potentialColumn :=
      paired_negative_trace_readback (C := C) (F := F8) Xi8 operatorValue traceValue potentialColumn
        plusValue minusValue hd hp hm
    run_tac do liftM (recordBoundary "EXACT_NEGATIVE_TRACE_AND_POTENTIAL_REJOINED")
    exact joined
  run_tac do liftM (recordBoundary "THE_SAME_PNORM_POINTWISE_WITH_LITERAL_CURVATURE_POTENTIAL")
  have hFormula (Q : Z → M8) (hQ : ContDiffOn ℝ ∞ Q Ω) (z : Z) (hz : z ∈ Ω) (ξ : F8) :
      Pnorm Q z ξ = -(trace Q z ξ) + Xi8 (potentialValue z (Xi8.symm (Q z ξ))) := by
    rcases z with ⟨x,y⟩
    exact hFormulaComponents Q hQ x y hz.1 hz.2 ξ
  run_tac do liftM (recordBoundary "NATIVE_OPERATOR_FORMULA_ON_THE_ENTIRE_ORIGINAL_NORMAL_PRODUCT")
  let one : Z → M8 := fun _ => ContinuousLinearMap.id ℂ F8
  let Vpot : Z → M8 := fun z => Pnorm one z + trace one z
  have hOne : ContDiffOn ℝ ∞ one Ω := contDiffOn_const
  have hVpot : ContDiffOn ℝ ∞ Vpot Ω := (hPnorm one hOne).add (hTraceSmooth one hOne)
  run_tac do liftM (recordBoundary "ORIGINAL_POTENTIAL_SMOOTH_FROM_IDENTITY_COLUMN")
  have hVpotValue (z : Z) (hz : z ∈ Ω) (ξ : F8) :
      let traceOnId : F8 := trace one z ξ
      let potentialOnId : F8 := Xi8 (potentialValue z (Xi8.symm ξ))
      Pnorm one z ξ + traceOnId = potentialOnId := by
    intro traceOnId potentialOnId
    let readPotential (input : F8) : F8 := Xi8 (potentialValue z (Xi8.symm input))
    have hNative := hFormula one hOne z hz ξ
    run_tac do liftM (recordBoundary "NATIVE_IDENTITY_COLUMN_FORMULA_READY")
    have hId : one z ξ = ξ := rfl
    have hArg : readPotential (one z ξ) = readPotential ξ := congrArg readPotential hId
    have hRight : -traceOnId + readPotential (one z ξ) = -traceOnId + potentialOnId :=
      congrArg (fun u : F8 => -traceOnId + u) hArg
    have hNative' : Pnorm one z ξ = -traceOnId + potentialOnId :=
      hNative.trans hRight
    run_tac do liftM (recordBoundary "NATIVE_IDENTITY_COLUMN_VALUE_FIXED")
    exact add_trace_cancel traceOnId potentialOnId (Pnorm one z ξ) hNative'
  run_tac do liftM (recordBoundary "ORIGINAL_POTENTIAL_EVALUATED_IN_ITS_NATIVE_COLUMNS")
  refine ⟨Vpot, hVpot, ?_, ?_⟩
  · intro z hz u
    have hValue : Vpot z (Xi8 u) = Xi8 (potentialValue z u) :=
      (hVpotValue z hz (Xi8 u)).trans
        (congrArg (fun v : Pair => Xi8 (potentialValue z v)) (Xi8.symm_apply_apply u))
    exact hValue
  · intro Q hQ z hz
    refine ContinuousLinearMap.ext fun ξ => ?_
    have hSame : Psharp Q z ξ = Pnorm Q z ξ :=
      DFunLike.congr_fun (hAgree Q hQ hz) ξ
    have hNative := hFormula Q hQ z hz ξ
    have hPot : Xi8 (potentialValue z (Xi8.symm (Q z ξ))) = Vpot z (Q z ξ) :=
      (hVpotValue z hz (Q z ξ)).symm
    have hValue : Psharp Q z ξ = -(trace Q z ξ) + Vpot z (Q z ξ) :=
      hSame.trans (hNative.trans (congrArg (fun a : F8 => -(trace Q z ξ) + a) hPot))
    run_tac do liftM (recordBoundary "PERF_FINAL_TERMS_READY")
    exact hValue



run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualNormalDiracSquareLocalPotential
