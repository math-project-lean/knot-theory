import KnotHolonomy.ProofExecution20261113.S4ActualJointGaussianParametrix
import KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianCutoffResidual
import KnotHolonomy.ProofExecution20261113.NativePhysicalSquareOnJointNormalCoefficients
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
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
  let message := s!"B671:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ce8d4dff6952_B671_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B671" then
    IO.FS.withFile "B671_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

namespace KnotHolonomy.ProofExecution20261113.S4ActualPhysicalGaussianCutoffPatch

universe u

run_cmd recordBoundary "BEGIN"

private abbrev E4Local := EuclideanSpace ℝ (Fin 4)
private abbrev ZLocal := E4Local × E4Local
private abbrev TZ := ℝ × ZLocal
private abbrev Spin := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev PairLocal := WithLp 2 (Spin × Spin)
private abbrev SpinOp := Spin →L[ℂ] Spin
private abbrev direction (i : Fin 4) : E4Local := EuclideanSpace.single i (1 : ℝ)

private def literalAction (Ac : Bool → Fin 4 → E4Local → SpinOp) (Bc : Bool → E4Local → SpinOp)
    (s : Bool) (f : E4Local → Spin) (x : E4Local) : Spin :=
  (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (direction i))) + Bc s x (f x)

section ParametricOperator

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

private abbrev Mat := F →L[ℂ] F

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private def literalDirac (Ac : Bool → Fin 4 → E4Local → SpinOp) (Bc : Bool → E4Local → SpinOp)
    (G : E4Local → PairLocal →L[ℂ] F) (H : E4Local → F →L[ℂ] PairLocal)
    (f : E4Local → F) (x : E4Local) : F :=
  G x (WithLp.toLp 2
    (literalAction Ac Bc true (fun y => (WithLp.ofLp (H y (f y))).2) x,
     literalAction Ac Bc false (fun y => (WithLp.ofLp (H y (f y))).1) x))

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem literalDirac_germ (Ac : Bool → Fin 4 → E4Local → SpinOp) (Bc : Bool → E4Local → SpinOp)
    (G : E4Local → PairLocal →L[ℂ] F) (H : E4Local → F →L[ℂ] PairLocal)
    {f g : E4Local → F} {x : E4Local} (h : f =ᶠ[𝓝 x] g) :
    literalDirac Ac Bc G H f x = literalDirac Ac Bc G H g x := by
  have hfst : (fun y => (WithLp.ofLp (H y (f y))).1) =ᶠ[𝓝 x]
      (fun y => (WithLp.ofLp (H y (g y))).1) := h.mono (fun y hy => congrArg (fun v : F => (WithLp.ofLp (H y v)).1) hy)
  have hsnd : (fun y => (WithLp.ofLp (H y (f y))).2) =ᶠ[𝓝 x]
      (fun y => (WithLp.ofLp (H y (g y))).2) := h.mono (fun y hy => congrArg (fun v : F => (WithLp.ofLp (H y v)).2) hy)
  simp only [literalDirac,literalAction,hfst.fderiv_eq,hsnd.fderiv_eq,hfst.eq_of_nhds,hsnd.eq_of_nhds]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem literalDirac_zero (Ac : Bool → Fin 4 → E4Local → SpinOp) (Bc : Bool → E4Local → SpinOp)
    (G : E4Local → PairLocal →L[ℂ] F) (H : E4Local → F →L[ℂ] PairLocal) (x : E4Local) :
    literalDirac Ac Bc G H (fun _ => (0 : F)) x = 0 := by
  simp [literalDirac,literalAction]
  change (G x) (0 : PairLocal) = 0
  exact map_zero _

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem literalDirac_square_zero (Ac : Bool → Fin 4 → E4Local → SpinOp)
    (Bc : Bool → E4Local → SpinOp) (G : E4Local → PairLocal →L[ℂ] F) (H : E4Local → F →L[ℂ] PairLocal)
    {f : E4Local → F} {x : E4Local} (h : f =ᶠ[𝓝 x] fun _ => 0) :
    literalDirac Ac Bc G H (literalDirac Ac Bc G H f) x = 0 := by
  obtain ⟨U,hEq,hU,hx⟩ := eventually_nhds_iff.mp h
  have hD : literalDirac Ac Bc G H f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hmem : ∀ᶠ z in 𝓝 y, z ∈ U := hU.mem_nhds hy
    have hfy : f =ᶠ[𝓝 y] fun _ => 0 := hmem.mono hEq
    exact (literalDirac_germ Ac Bc G H hfy).trans (literalDirac_zero Ac Bc G H y)
  exact (literalDirac_germ Ac Bc G H hD).trans (literalDirac_zero Ac Bc G H x)

private def physicalSlice (t : ℝ) (y : E4Local) (x : E4Local) : TZ := (t,(x,y))

private theorem physicalSlice_smooth (t : ℝ) (y : E4Local) :
    ContDiff ℝ ∞ (physicalSlice t y) :=
  contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)

private theorem physicalSlice_derivative (t : ℝ) (x y v : E4Local) :
    fderiv ℝ (physicalSlice t y) x v = (0,(v,0)) := by
  let J : E4Local →L[ℝ] TZ :=
    (ContinuousLinearMap.inr ℝ ℝ ZLocal).comp (ContinuousLinearMap.inl ℝ E4Local E4Local)
  have heq : (fun q : E4Local => J q + (t,((0 : E4Local),y))) = physicalSlice t y := by
    funext q
    simp [J,physicalSlice]
  have h : HasFDerivAt (physicalSlice t y) J x := by
    simpa only [heq] using J.hasFDerivAt.add_const (t,((0 : E4Local),y))
  rw [h.fderiv]
  rfl

private theorem comp_smooth_on {V S T D : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedSpace ℝ S] [IsScalarTower ℝ ℂ S]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [NormedSpace ℝ T] [IsScalarTower ℝ ℂ T]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Set D} {A : D → S →L[ℂ] T} {B : D → V →L[ℂ] S}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun x => (A x).comp (B x)) U :=
  ((ContinuousLinearMap.compL ℂ V S T).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff
    |>.comp_contDiffOn (hA.prodMk hB)

private def projSpin (s : Bool) : PairLocal →L[ℂ] Spin :=
  if s then WithLp.sndL 2 ℂ Spin Spin else WithLp.fstL 2 ℂ Spin Spin

private def pairInl : Spin →L[ℂ] PairLocal :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ Spin Spin)

private def pairInr : Spin →L[ℂ] PairLocal :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ Spin Spin)

private def pairOperator (L R : F →L[ℂ] Spin) : F →L[ℂ] PairLocal :=
  pairInl.comp L + pairInr.comp R

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem pairOperator_eval (L R : F →L[ℂ] Spin) (v : F) :
    pairOperator L R v = WithLp.toLp 2 (L v,R v) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).injective
  simp [pairOperator,pairInl,pairInr]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem pairOperator_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {W : Set D} {L R : D → F →L[ℂ] Spin}
    (hL : ContDiffOn ℝ ∞ L W) (hR : ContDiffOn ℝ ∞ R W) :
    ContDiffOn ℝ ∞ (fun x => pairOperator (L x) (R x)) W :=
  (comp_smooth_on contDiffOn_const hL).add (comp_smooth_on contDiffOn_const hR)

private def liftedInput (H : E4Local → F →L[ℂ] PairLocal)
    (s : Bool) (Q : TZ → @Mat F _ _) (z : TZ) : F →L[ℂ] Spin :=
  (projSpin s).comp ((H z.2.1).comp (Q z))

private def liftedAction (Ac : Bool → Fin 4 → E4Local → SpinOp) (Bc : Bool → E4Local → SpinOp)
    (s : Bool) (f : TZ → F →L[ℂ] Spin) (z : TZ) : F →L[ℂ] Spin :=
  (∑ i : Fin 4, (Ac s i z.2.1).comp (fderiv ℝ f z (0,(direction i,0)))) +
    (Bc s z.2.1).comp (f z)

private def liftedDirac (Ac : Bool → Fin 4 → E4Local → SpinOp) (Bc : Bool → E4Local → SpinOp)
    (G : E4Local → PairLocal →L[ℂ] F) (H : E4Local → F →L[ℂ] PairLocal)
    (Q : TZ → @Mat F _ _) (z : TZ) : @Mat F _ _ :=
  (G z.2.1).comp (pairOperator
    (liftedAction Ac Bc true (liftedInput H true Q) z)
    (liftedAction Ac Bc false (liftedInput H false Q) z))

private theorem liftedDirac_smooth
    {Ac : Bool → Fin 4 → E4Local → SpinOp} {Bc : Bool → E4Local → SpinOp}
    {G : E4Local → PairLocal →L[ℂ] F} {H : E4Local → F →L[ℂ] PairLocal}
    {O : Set E4Local} {W : Set TZ} (hW : IsOpen W)
    (hMaps : MapsTo (fun z : TZ => z.2.1) W O)
    (hAc : ∀ s i, ContDiffOn ℝ ∞ (Ac s i) O)
    (hBc : ∀ s, ContDiffOn ℝ ∞ (Bc s) O)
    (hG : ContDiffOn ℝ ∞ G O) (hH : ContDiffOn ℝ ∞ H O)
    {Q : TZ → @Mat F _ _} (hQ : ContDiffOn ℝ ∞ Q W) :
    ContDiffOn ℝ ∞ (liftedDirac Ac Bc G H Q) W := by
  have hLeft : ContDiff ℝ ∞ (fun z : TZ => z.2.1) := contDiff_fst.comp contDiff_snd
  have hAct (s : Bool) : ContDiffOn ℝ ∞ (liftedAction Ac Bc s (liftedInput H s Q)) W := by
    have hIn : ContDiffOn ℝ ∞ (liftedInput H s Q) W :=
      comp_smooth_on contDiffOn_const (comp_smooth_on (hH.comp hLeft.contDiffOn hMaps) hQ)
    have hDiff := ((contDiffOn_infty_iff_fderiv_of_isOpen hW).1 hIn).2
    unfold liftedAction
    exact (ContDiffOn.sum fun i _ =>
      comp_smooth_on ((hAc s i).comp hLeft.contDiffOn hMaps) (hDiff.clm_apply contDiffOn_const)).add
      (comp_smooth_on ((hBc s).comp hLeft.contDiffOn hMaps) hIn)
  exact comp_smooth_on (hG.comp hLeft.contDiffOn hMaps) (pairOperator_smooth (hAct true) (hAct false))

private theorem liftedDirac_slice
    {Ac : Bool → Fin 4 → E4Local → SpinOp} {Bc : Bool → E4Local → SpinOp}
    {G : E4Local → PairLocal →L[ℂ] F} {H : E4Local → F →L[ℂ] PairLocal}
    {O : Set E4Local} {W : Set TZ} (hW : IsOpen W)
    (hMaps : MapsTo (fun z : TZ => z.2.1) W O)
    (hH : ContDiffOn ℝ ∞ H O)
    {Q : TZ → @Mat F _ _} (hQ : ContDiffOn ℝ ∞ Q W)
    {t : ℝ} {w : ZLocal} (hw : (t,w) ∈ W) (v : F) :
    liftedDirac Ac Bc G H Q (t,w) v =
      literalDirac Ac Bc G H (fun x => Q (t,(x,w.2)) v) w.1 := by
  have hLeft : ContDiff ℝ ∞ (fun z : TZ => z.2.1) := contDiff_fst.comp contDiff_snd
  have hIn (s : Bool) : ContDiffOn ℝ ∞ (liftedInput H s Q) W :=
    comp_smooth_on contDiffOn_const (comp_smooth_on (hH.comp hLeft.contDiffOn hMaps) hQ)
  have hDerivative (s : Bool) (i : Fin 4) :
      fderiv ℝ (fun x => liftedInput H s Q (physicalSlice t w.2 x) v) w.1 (direction i) =
        (fderiv ℝ (liftedInput H s Q) (t,w) (0,(direction i,0))) v := by
    let ev : (F →L[ℂ] Spin) →L[ℝ] Spin := (ContinuousLinearMap.apply ℂ Spin v).restrictScalars ℝ
    have hf := ((hIn s).differentiableOn (by simp) (t,w) hw).differentiableAt (hW.mem_nhds hw)
    have hf' : DifferentiableAt ℝ (liftedInput H s Q) (physicalSlice t w.2 w.1) := hf
    have hfd := hf'.hasFDerivAt.comp w.1 ((physicalSlice_smooth t w.2).differentiable (by simp) w.1).hasFDerivAt
    have h := congrArg (fun D : E4Local →L[ℝ] Spin => D (direction i))
      (ev.hasFDerivAt.comp w.1 hfd).fderiv
    simp only [ContinuousLinearMap.comp_apply,physicalSlice_derivative] at h
    exact h
  unfold liftedDirac literalDirac literalAction
  simp only [ContinuousLinearMap.comp_apply,pairOperator_eval,liftedAction,add_apply,
    sum_apply,← hDerivative]
  simp only [liftedInput,physicalSlice,projSpin,ite_true,ite_false,Bool.false_eq_true,
    ContinuousLinearMap.comp_apply,WithLp.sndL_apply,WithLp.fstL_apply]
  rfl

end ParametricOperator

run_cmd recordBoundary "COMPLEX_OPERATOR_AND_EXACT_FIRST_VARIABLE_READOUT"

private def kernelGauss (φ : ZLocal → ℝ) (t : ℝ) (w : ZLocal) : ℝ :=
  ((4 * Real.pi * t)^2)⁻¹ * Real.exp (-(φ w) / t)

private theorem kernelGauss_nonneg (φ : ZLocal → ℝ) (t : ℝ) (w : ZLocal) :
    0 ≤ kernelGauss φ t w :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_nonneg _)

private theorem kernelGauss_smooth {φ : ZLocal → ℝ} {V : Set ZLocal}
    (hφ : ContDiffOn ℝ ∞ φ V) :
    ContDiffOn ℝ ∞ (fun z : TZ => kernelGauss φ z.1 z.2) (Ioi (0:ℝ) ×ˢ V) := by
  let W := Ioi (0:ℝ) ×ˢ V
  have hTime : ContDiffOn ℝ ∞ (fun z : TZ => z.1) W := contDiff_fst.contDiffOn
  have hPhase : ContDiffOn ℝ ∞ (fun z : TZ => φ z.2) W :=
    hφ.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  exact ((contDiffOn_const.mul hTime).pow 2 |>.inv
      (fun z hz => pow_ne_zero 2 (mul_ne_zero (by positivity) (ne_of_gt hz.1)))).mul
    ((hPhase.neg.div hTime (fun _ hz => ne_of_gt hz.1)).exp)

private theorem compact_cut_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : ZLocal → ℝ} {K V : Set ZLocal} {f : ZLocal → F}
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hχ : ContDiff ℝ ∞ χ) (hSupp : tsupport χ ⊆ K) (hf : ContDiffOn ℝ ∞ f V) :
    ContDiff ℝ ∞ (fun w => χ w • f w) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ V
  · exact (hχ.contDiffOn.smul hf).contDiffAt (hV.mem_nhds hw)
  · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show w ∉ K from fun h => hw (hKV h))] with z hz
    have hχz : χ z = 0 := by
      by_contra h
      exact hz (hSupp (subset_tsupport χ h))
    simp only [hχz,zero_smul]

section PatchCalculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

private def coefficients (U : ℕ → ZLocal → @Mat F _ _) (χ : ZLocal → ℝ) (j : ℕ) (w : ZLocal) :
    @Mat F _ _ := χ w • U j w

private def poly (U : ℕ → ZLocal → @Mat F _ _) (k : ℕ) (t : ℝ) (w : ZLocal) : @Mat F _ _ :=
  ∑ j ∈ Finset.range (k+1), (t^j) • U j w

private def rawKernel (φ : ZLocal → ℝ) (U : ℕ → ZLocal → @Mat F _ _)
    (k : ℕ) (t : ℝ) (w : ZLocal) : @Mat F _ _ :=
  kernelGauss φ t w • poly U k t w

private def cutKernel (φ χ : ZLocal → ℝ) (U : ℕ → ZLocal → @Mat F _ _)
    (k : ℕ) (t : ℝ) (w : ZLocal) : @Mat F _ _ :=
  χ w • rawKernel φ U k t w

private def cutDerivative (φ χ : ZLocal → ℝ) (U : ℕ → ZLocal → @Mat F _ _)
    (k : ℕ) (t : ℝ) (w : ZLocal) : @Mat F _ _ :=
  χ w • (kernelGauss φ t w • (((-2)/t + φ w/t^2) • poly U k t w +
    ∑ j ∈ Finset.range (k+1), ((j : ℝ)*t^(j-1)) • U j w))

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private def literalSymbol (Ac : Bool → Fin 4 → E4Local → SpinOp)
    (G : E4Local → PairLocal →L[ℂ] F) (H : E4Local → F →L[ℂ] PairLocal)
    (b : E4Local → ℝ) (x : E4Local) (v : F) : F :=
  let u := WithLp.ofLp (H x v)
  G x (WithLp.toLp 2
    (∑ i : Fin 4, fderiv ℝ b x (direction i) • Ac true i x u.2,
     ∑ i : Fin 4, fderiv ℝ b x (direction i) • Ac false i x u.1))

private def cutoffError (Ac : Bool → Fin 4 → E4Local → SpinOp) (Bc : Bool → E4Local → SpinOp)
    (G : E4Local → PairLocal →L[ℂ] F) (H : E4Local → F →L[ℂ] PairLocal)
    (φ χ : ZLocal → ℝ) (U : ℕ → ZLocal → @Mat F _ _) (k : ℕ) (t : ℝ) (w : ZLocal) (v : F) : F :=
  let b := fun x : E4Local => χ (x,w.2)
  let f := fun x : E4Local => rawKernel φ U k t (x,w.2) v
  literalSymbol Ac G H b w.1 (literalDirac Ac Bc G H f w.1) +
    literalDirac Ac Bc G H (fun x => literalSymbol Ac G H b x (f x)) w.1

private theorem cutKernel_and_dot_smooth_on
    {φ χ : ZLocal → ℝ} {U : ℕ → ZLocal → @Mat F _ _} {V : Set ZLocal}
    (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiffOn ℝ ∞ φ V)
    (hU : ∀ j, ContDiffOn ℝ ∞ (U j) V) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun z : TZ => cutKernel φ χ U k z.1 z.2) (Ioi (0:ℝ) ×ˢ V) ∧
    ContDiffOn ℝ ∞ (fun z : TZ => cutDerivative φ χ U k z.1 z.2) (Ioi (0:ℝ) ×ˢ V) := by
  let W := Ioi (0:ℝ) ×ˢ V
  have hTime : ContDiffOn ℝ ∞ (fun z : TZ => z.1) W := contDiff_fst.contDiffOn
  have hPhase : ContDiffOn ℝ ∞ (fun z : TZ => φ z.2) W :=
    hφ.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  have hχW : ContDiffOn ℝ ∞ (fun z : TZ => χ z.2) W :=
    (hχ.comp contDiff_snd).contDiffOn
  have hGauss := kernelGauss_smooth hφ
  have hUW (j : ℕ) : ContDiffOn ℝ ∞ (fun z : TZ => U j z.2) W :=
    (hU j).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  have hPoly : ContDiffOn ℝ ∞ (fun z : TZ => poly U k z.1 z.2) W :=
    ContDiffOn.sum (fun j _ => (hTime.pow j).smul (hUW j))
  refine ⟨hχW.smul (hGauss.smul hPoly),?_⟩
  have hFactor : ContDiffOn ℝ ∞ (fun z : TZ => (-2)/z.1+φ z.2/z.1^2) W :=
    (contDiffOn_const.div hTime (fun _ hz => ne_of_gt hz.1)).add
      (hPhase.div (hTime.pow 2) (fun _ hz => pow_ne_zero _ (ne_of_gt hz.1)))
  have hPolyDot : ContDiffOn ℝ ∞ (fun z : TZ =>
      ∑ j ∈ Finset.range (k+1), ((j : ℝ)*z.1^(j-1)) • U j z.2) W :=
    ContDiffOn.sum (fun j _ => (contDiffOn_const.mul (hTime.pow (j-1))).smul (hUW j))
  exact hχW.smul (hGauss.smul ((hFactor.smul hPoly).add hPolyDot))

private theorem compact_coefficients_bounds {χ : ZLocal → ℝ} {U : ℕ → ZLocal → @Mat F _ _}
    {K V : Set ZLocal} (hK : IsCompact K) (hKV : K ⊆ V)
    (hSupp : tsupport χ ⊆ K) (hχ : ContDiff ℝ ∞ χ)
    (hU : ∀ j, ContDiffOn ℝ ∞ (U j) V) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ ∀ j w, ‖coefficients U χ j w‖ ≤ B j := by
  classical
  have h (j : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ w ∈ K, ‖coefficients U χ j w‖ ≤ b := by
    have hCont : ContinuousOn (coefficients U χ j) K :=
      (hχ.contDiffOn.smul ((hU j).mono hKV)).continuousOn
    obtain ⟨b,hb,hUpper⟩ := (hK.image_of_continuousOn hCont).isBounded.exists_pos_norm_le
    exact ⟨b,hb,fun w hw => hUpper _ ⟨w,hw,rfl⟩⟩
  choose B hB hNorm using h
  refine ⟨B,(fun j => (hB j).le),?_⟩
  intro j w
  by_cases hw : w ∈ K
  · exact hNorm j w hw
  · have hχz : χ w = 0 := by
      by_contra h
      exact hw (hSupp (subset_tsupport χ h))
    simpa [coefficients,hχz] using (hB j).le

private theorem cutoff_heat_bounds {φ χ : ZLocal → ℝ} {U : ℕ → ZLocal → @Mat F _ _}
    {K V : Set ZLocal} (hK : IsCompact K) (hKV : K ⊆ V)
    (hSupp : tsupport χ ⊆ K) (hχ : ContDiff ℝ ∞ χ)
    (hU : ∀ j, ContDiffOn ℝ ∞ (U j) V) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : ZLocal) (v : F),
      ‖cutKernel φ χ U k t w v‖ ≤ C * kernelGauss φ t w * ‖v‖ ∧
      ‖cutKernel φ χ U k t w v - kernelGauss φ t w • coefficients U χ 0 w v‖ ≤
        C * t * kernelGauss φ t w * ‖v‖ := by
  obtain ⟨B,hB,hUbound⟩ := compact_coefficients_bounds hK hKV hSupp hχ hU
  let Cfull := ∑ j ∈ Finset.range (k+1), B j
  let Ctail := ∑ j ∈ Finset.range k, B (j+1)
  refine ⟨Cfull+Ctail,add_nonneg (Finset.sum_nonneg (fun i _ => hB i))
      (Finset.sum_nonneg (fun i _ => hB (i+1))),?_⟩
  intro t ht ht₁ w v
  let g := kernelGauss φ t w
  let a := fun j : ℕ => coefficients U χ j w v
  have hg : 0 ≤ g := kernelGauss_nonneg φ t w
  have ha (j : ℕ) : ‖a j‖ ≤ B j * ‖v‖ :=
    ((coefficients U χ j w).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hUbound j w) (norm_nonneg _))
  have hRead : cutKernel φ χ U k t w v = g • ∑ j ∈ Finset.range (k+1), (t^j) • a j := by
    simp only [cutKernel,rawKernel,poly,coefficients,g,a,smul_apply,Finset.smul_sum,sum_apply,smul_smul]
    exact Finset.sum_congr rfl (fun _ _ => by congr 1; ring)
  have hFull : ‖∑ j ∈ Finset.range (k+1), (t^j) • a j‖ ≤ Cfull * ‖v‖ := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => by
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg ht.le j)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.le ht₁)).trans (ha j))
  have hTail : ‖∑ j ∈ Finset.range k, t^(j+1) • a (j+1)‖ ≤ t * Ctail * ‖v‖ := by
    apply (norm_sum_le _ _).trans
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => by
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg ht.le _),pow_succ]
      calc
        _ ≤ t * ‖a (j+1)‖ := by
          rw [mul_comm (t^j) t,mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.le ht₁)) ht.le
        _ ≤ (t * B (j+1)) * ‖v‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ha _) ht.le)
  constructor
  · rw [hRead,norm_smul,Real.norm_of_nonneg hg]
    calc
      _ ≤ g * (Cfull * ‖v‖) := mul_le_mul_of_nonneg_left hFull hg
      _ = Cfull * g * ‖v‖ := by ring
      _ ≤ (Cfull+Ctail) * g * ‖v‖ := by
        have hCtail : 0 ≤ Ctail := Finset.sum_nonneg (fun i _ => hB (i+1))
        gcongr
        exact le_add_of_nonneg_right hCtail
  · rw [hRead, Finset.sum_range_succ']
    simp only [pow_zero,one_smul]
    change ‖g • (_ + a 0) - g • a 0‖ ≤ _
    rw [smul_add,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hg]
    calc
      _ ≤ g * (t * Ctail * ‖v‖) := mul_le_mul_of_nonneg_left hTail hg
      _ = Ctail * t * g * ‖v‖ := by ring
      _ ≤ (Cfull+Ctail) * t * g * ‖v‖ := by
        have hCfull : 0 ≤ Cfull := Finset.sum_nonneg (fun i _ => hB i)
        gcongr
        exact le_add_of_nonneg_left hCfull

end PatchCalculus

run_cmd recordBoundary "JOINT_POSITIVE_TIME_SMOOTHNESS_AND_COMPACT_LEADING_BOUND"

section CutoffAssembly

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

private def patchConclusion
    (Ac : Bool → Fin 4 → E4Local → SpinOp) (Bc : Bool → E4Local → SpinOp)
    (G : E4Local → PairLocal →L[ℂ] F) (H : E4Local → F →L[ℂ] PairLocal)
    (φ χ : ZLocal → ℝ) (k : ℕ) (U L : ℕ → ZLocal → @Mat F _ _)
    (Pr : E4Local → @Mat F _ _) (Y : Set E4Local) (K : Set ZLocal) (ε : ℝ) : Prop :=
    let C₀ := coefficients U χ
    let gauss := kernelGauss φ
    let Kχ := cutKernel φ χ U k
    let dotχ := cutDerivative φ χ U k
    let Dp := literalDirac Ac Bc G H
    let error := cutoffError Ac Bc G H φ χ U k
             ∃ Rχ : ℝ → ZLocal → @Mat F _ _,
               (∀ j, ContDiff ℝ ∞ (C₀ j)) ∧
               (∀ y ∈ Y, χ (y,y) = 1 → C₀ 0 (y,y) = Pr y) ∧
               (∀ (t : ℝ), 0 < t → ∀ w ∉ K, Kχ t w = 0 ∧ dotχ t w = 0 ∧ Rχ t w = 0) ∧
               (∀ (t : ℝ), 0 < t → ContDiff ℝ ∞ (Kχ t)) ∧
               ContDiffOn ℝ ∞ (fun z : ℝ × ZLocal => Kχ z.1 z.2) (Ioi (0 : ℝ) ×ˢ Set.univ) ∧
               ContDiffOn ℝ ∞ (fun z : ℝ × ZLocal => Rχ z.1 z.2) (Ioi (0 : ℝ) ×ˢ Set.univ) ∧
               (∀ (t : ℝ), 0 < t → ∀ (w : ZLocal) (v : F),
                 Pr w.1 (Kχ t w v) = Kχ t w v ∧
                 Kχ t w (Pr w.2 v) = Kχ t w v ∧
                 HasDerivAt (fun s : ℝ => Kχ s w v) (dotχ t w v) t ∧
                 dotχ t w v + Dp (Dp (fun x : E4Local => Kχ t (x,w.2) v)) w.1 = Rχ t w v ∧
                 Rχ t w v = (χ w * (gauss t w * t ^ k)) • L k w v + error t w v) ∧
               ∃ C : ℝ, 0 ≤ C ∧
                 ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : ZLocal) (v : F),
                   ‖Kχ t w v‖ ≤ C * gauss t w * ‖v‖ ∧
                   ‖Kχ t w v - gauss t w • C₀ 0 w v‖ ≤ C * t * gauss t w * ‖v‖ ∧
                   ‖Rχ t w v‖ ≤ C * (gauss t w * t ^ k + (t ^ 3)⁻¹ * Real.exp (-ε / t)) * ‖v‖

private theorem assemble_cutoff_patch
    {Ac : Bool → Fin 4 → E4Local → SpinOp} {Bc : Bool → E4Local → SpinOp}
    {G : E4Local → PairLocal →L[ℂ] F} {H : E4Local → F →L[ℂ] PairLocal}
    {φ χ : ZLocal → ℝ} {k : ℕ} {U L : ℕ → ZLocal → @Mat F _ _}
    {Pr : E4Local → @Mat F _ _} {Y O : Set E4Local} {K V : Set ZLocal} {ε : ℝ}
    (hV : IsOpen V) (hVO : V ⊆ O ×ˢ O) (hK : IsCompact K) (hKV : K ⊆ V)
    (hχ : ContDiff ℝ ∞ χ) (hSupp : tsupport χ ⊆ K) (hφ : ContDiffOn ℝ ∞ φ V)
    (hAc : ∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) (hBc : ∀ s, ContDiffOn ℝ ∞ (Bc s) O)
    (hG : ContDiffOn ℝ ∞ G O) (hH : ContDiffOn ℝ ∞ H O)
    (hU : ∀ j, ContDiffOn ℝ ∞ (U j) V)
    (hUDiag : ∀ y ∈ Y, U 0 (y,y) = Pr y)
    (hUProj : ∀ j (w : ZLocal), w ∈ V → ∀ v : F,
      Pr w.1 (U j w v) = U j w v ∧ U j w (Pr w.2 v) = U j w v)
    (hCutEq : ∀ (t : ℝ), 0 < t → ∀ w : ZLocal, ∀ v : F,
      HasDerivAt (fun s => cutKernel φ χ U k s w v) (cutDerivative φ χ U k t w v) t ∧
      cutDerivative φ χ U k t w v + literalDirac Ac Bc G H
        (literalDirac Ac Bc G H (fun x => cutKernel φ χ U k t (x,w.2) v)) w.1 =
        (χ w * (kernelGauss φ t w * t^k)) • L k w v + cutoffError Ac Bc G H φ χ U k t w v)
    (hCutBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : ZLocal) (v : F),
      ‖cutoffError Ac Bc G H φ χ U k t w v‖ ≤ B * (t^3)⁻¹ * Real.exp (-ε / t) * ‖v‖ ∧
      ‖(χ w * (kernelGauss φ t w * t^k)) • L k w v‖ ≤
        B * (kernelGauss φ t w * t^k) * ‖v‖) :
    patchConclusion Ac Bc G H φ χ k U L Pr Y K ε := by
  classical
  unfold patchConclusion
  dsimp only
  let W : Set TZ := Ioi (0:ℝ) ×ˢ V
  let Kχ := cutKernel φ χ U k
  let dotχ := cutDerivative φ χ U k
  let q : TZ → @Mat F _ _ := fun z => Kχ z.1 z.2
  let D := liftedDirac Ac Bc G H
  let Rχ : ℝ → ZLocal → @Mat F _ _ := fun t w =>
    if w ∈ V then dotχ t w + D (D q) (t,w) else 0
  let Dp := literalDirac Ac Bc G H
  have hWOpen : IsOpen W := isOpen_Ioi.prod hV
  have hMaps : MapsTo (fun z : TZ => z.2.1) W O := fun _ hz => (hVO hz.2).1
  obtain ⟨hQ,hDot⟩ := cutKernel_and_dot_smooth_on hχ hφ hU k
  have hD₁ : ContDiffOn ℝ ∞ (D q) W := liftedDirac_smooth hWOpen hMaps hAc hBc hG hH hQ
  have hD₂ : ContDiffOn ℝ ∞ (D (D q)) W := liftedDirac_smooth hWOpen hMaps hAc hBc hG hH hD₁
  have hRead {t : ℝ} (ht : 0 < t) {w : ZLocal} (hw : w ∈ V) (v : F) :
      D (D q) (t,w) v = Dp (Dp (fun x => Kχ t (x,w.2) v)) w.1 := by
    have hw' : (t,w) ∈ W := ⟨ht,hw⟩
    have hFirst : ∀ᶠ x in 𝓝 w.1, physicalSlice t w.2 x ∈ W :=
      ((physicalSlice_smooth t w.2).continuous.tendsto w.1).eventually (hWOpen.mem_nhds hw')
    have hNear : (fun x => D q (t,(x,w.2)) v) =ᶠ[𝓝 w.1] Dp (fun x => Kχ t (x,w.2) v) :=
      hFirst.mono (fun x hx => liftedDirac_slice hWOpen hMaps hH hQ (t:=t) (w:=(x,w.2)) hx v)
    exact (liftedDirac_slice hWOpen hMaps hH hD₁ hw' v).trans (literalDirac_germ Ac Bc G H hNear)
  have hχZero {w : ZLocal} (hw : w ∉ K) : χ w = 0 := by
    by_contra h
    exact hw (hSupp (subset_tsupport χ h))
  have hKZero (t : ℝ) {w : ZLocal} (hw : w ∉ K) : Kχ t w = 0 := by
    simp only [Kχ,cutKernel,hχZero hw,zero_smul]
  have hDotZero (t : ℝ) {w : ZLocal} (hw : w ∉ K) : dotχ t w = 0 := by
    simp only [dotχ,cutDerivative,hχZero hw,zero_smul]
  have hSquareZero (t : ℝ) {w : ZLocal} (hw : w ∉ K) (v : F) :
      Dp (Dp (fun x => Kχ t (x,w.2) v)) w.1 = 0 := by
    apply literalDirac_square_zero
    have hAt : Continuous (fun x : E4Local => (x,w.2)) := continuous_id.prodMk continuous_const
    have hNear : ∀ᶠ x in 𝓝 w.1, (x,w.2) ∈ Kᶜ :=
      (hAt.tendsto w.1).eventually (hK.isClosed.isOpen_compl.mem_nhds hw)
    exact hNear.mono (fun x hx => congrArg (fun Q : @Mat F _ _ => Q v) (hKZero t hx))
  have hRFormula (t : ℝ) (ht : 0 < t) (w : ZLocal) (v : F) :
      dotχ t w v + Dp (Dp (fun x => Kχ t (x,w.2) v)) w.1 = Rχ t w v := by
    by_cases hw : w ∈ V
    · simp only [Rχ,hw,ite_true,add_apply,hRead ht hw]
    · have hwK : w ∉ K := fun h => hw (hKV h)
      simp only [Rχ,hw,ite_false,zero_apply,hDotZero t hwK,hSquareZero t hwK v,add_zero]
  have hRZero (t : ℝ) (ht : 0 < t) {w : ZLocal} (hw : w ∉ K) : Rχ t w = 0 := by
    ext v
    rw [← hRFormula t ht w v,hDotZero t hw,zero_apply,hSquareZero t hw v,add_zero]
  have hRLocal : ContDiffOn ℝ ∞ (fun z : TZ => Rχ z.1 z.2) W := by
    apply (hDot.add hD₂).congr
    intro z hz
    simp only [Rχ,hz.2,ite_true]
    rfl
  have hJointK : ContDiffOn ℝ ∞ (fun z : TZ => Kχ z.1 z.2) (Ioi (0:ℝ) ×ˢ (univ : Set ZLocal)) := by
    intro z hz
    by_cases hw : z.2 ∈ V
    · exact ((hQ.contDiffAt (hWOpen.mem_nhds ⟨hz.1,hw⟩))).contDiffWithinAt
    · have hzero : (fun q : TZ => Kχ q.1 q.2) =ᶠ[𝓝 z] fun _ => (0 : @Mat F _ _) := by
        have h := (continuous_snd.tendsto z).eventually
          (hK.isClosed.isOpen_compl.mem_nhds (show z.2 ∉ K from fun h => hw (hKV h)))
        exact h.mono (fun q hq => hKZero q.1 hq)
      exact (contDiffAt_const.congr_of_eventuallyEq hzero).contDiffWithinAt
  have hJointR : ContDiffOn ℝ ∞ (fun z : TZ => Rχ z.1 z.2) (Ioi (0:ℝ) ×ˢ (univ : Set ZLocal)) := by
    intro z hz
    by_cases hw : z.2 ∈ V
    · exact ((hRLocal.contDiffAt (hWOpen.mem_nhds ⟨hz.1,hw⟩))).contDiffWithinAt
    · have hzero : (fun q : TZ => Rχ q.1 q.2) =ᶠ[𝓝 z] fun _ => (0 : @Mat F _ _) := by
        have hNear : ∀ᶠ q in 𝓝 z, q ∈ Ioi (0:ℝ) ×ˢ Kᶜ :=
          (isOpen_Ioi.prod hK.isClosed.isOpen_compl).mem_nhds ⟨hz.1,fun h => hw (hKV h)⟩
        exact hNear.mono (fun q hq => hRZero q.1 hq.1 hq.2)
      exact (contDiffAt_const.congr_of_eventuallyEq hzero).contDiffWithinAt
  have hSmooth (t : ℝ) (ht : 0 < t) : ContDiff ℝ ∞ (Kχ t) := by
    rw [← contDiffOn_univ]
    exact hJointK.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht,mem_univ _⟩)
  have hProj (t : ℝ) (w : ZLocal) (v : F) :
      Pr w.1 (Kχ t w v) = Kχ t w v ∧ Kχ t w (Pr w.2 v) = Kχ t w v := by
    by_cases hw : w ∈ V
    · let PL := (Pr w.1).restrictScalars ℝ
      have hPL (v : F) : PL v = Pr w.1 v := rfl
      have hEval (u : F) : Kχ t w u = χ w • (kernelGauss φ t w •
          ∑ j ∈ Finset.range (k+1), (t^j) • U j w u) := by
        simp only [Kχ,cutKernel,rawKernel,poly,sum_apply,smul_apply]
      constructor
      · simp only [hEval]
        change PL (χ w • kernelGauss φ t w • ∑ j ∈ Finset.range (k+1), t^j • U j w v) = _
        simp only [map_smul,map_sum]
        simp only [hPL,(hUProj _ _ hw _).1]
      · simp only [hEval,(hUProj _ _ hw _).2]
    · simp only [hKZero t (show w ∉ K from fun h => hw (hKV h)),zero_apply,map_zero,and_self]
  refine ⟨Rχ,fun j => compact_cut_smooth hV hK hKV hχ hSupp (hU j),?_,?_,hSmooth,hJointK,hJointR,?_,?_⟩
  · intro y hy hχy
    rw [coefficients,hχy,one_smul,hUDiag y hy]
  · intro t ht w hw
    exact ⟨hKZero t hw,hDotZero t hw,hRZero t ht hw⟩
  · intro t ht w v
    have h := hCutEq t ht w v
    exact ⟨(hProj t w v).1,(hProj t w v).2,h.1,hRFormula t ht w v,(hRFormula t ht w v).symm.trans h.2⟩
  obtain ⟨C,hC,hCBound⟩ := cutoff_heat_bounds hK hKV hSupp hχ hU k
  obtain ⟨B,hB,hBBound⟩ := hCutBound
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  intro t ht ht₁ w v
  have hG0 := kernelGauss_nonneg φ t w
  have hCLe : C ≤ C+B := le_add_of_nonneg_right hB
  have hBLe : B ≤ C+B := le_add_of_nonneg_left hC
  obtain ⟨hHeat,hLeading⟩ := hCBound t ht ht₁ w v
  obtain ⟨hErrorB,hTermB⟩ := hBBound t ht ht₁ w v
  refine ⟨hHeat.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe hG0) (norm_nonneg _)),
    hLeading.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLe ht.le) hG0) (norm_nonneg _)),?_⟩
  have hRe := (hRFormula t ht w v).symm.trans (hCutEq t ht w v).2
  rw [hRe]
  calc
    _ ≤ ‖(χ w * (kernelGauss φ t w * t^k)) • L k w v‖ +
      ‖cutoffError Ac Bc G H φ χ U k t w v‖ := norm_add_le _ _
    _ ≤ B * (kernelGauss φ t w * t^k) * ‖v‖ + B * (t^3)⁻¹ * Real.exp (-ε / t) * ‖v‖ :=
      add_le_add hTermB hErrorB
    _ = B * (kernelGauss φ t w * t^k + (t^3)⁻¹ * Real.exp (-ε / t)) * ‖v‖ := by ring
    _ ≤ _ := by gcongr

end CutoffAssembly

run_cmd recordBoundary "ACTUAL_CUTOFF_PATCH_RESIDUAL_ASSEMBLY"

private theorem cutoff_from_original_B660 (n : ℕ) :
    let F := EuclideanSpace ℂ (Fin (n+n))
    let M := F →L[ℂ] F
    ∀ (O : Set E4Local), IsOpen O →
    ∀ (Ac : Bool → Fin 4 → E4Local → SpinOp) (Bc : Bool → E4Local → SpinOp)
      (G : E4Local → PairLocal →L[ℂ] F) (H : E4Local → F →L[ℂ] PairLocal),
    (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) →
    (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
    ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ H O →
    ∀ c : Bool,
    let φ := fun (w : ZLocal) =>
      (InnerProductGeometry.angle (sphereMap c w.2 : E5) (sphereMap c w.1 : E5)) ^ 2 / 4
    ∀ (V K Bnd : Set ZLocal),
    IsOpen V → V ⊆ O ×ˢ O → IsCompact K → K ⊆ V → Bnd ⊆ K →
    ContDiffOn ℝ ∞ φ V →
    ∀ (ε : ℝ), 0 < ε → (∀ w ∈ Bnd, ε ≤ φ w) →
    ∀ (χ : ZLocal → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
      (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) →
      (∀ w : ZLocal, w ∉ Bnd →
        (fun x : E4Local => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)) →
    ∀ (Uc Lc : ℕ → ZLocal → M),
      (∀ j, ContDiffOn ℝ ∞ (Uc j) V ∧ ContDiffOn ℝ ∞ (Lc j) V) →
    ∀ (k : ℕ),
      (∀ (t : ℝ), 0 < t → ∀ w ∈ V, ∀ v : F,
        let series := fun (s : ℝ) (w' : ZLocal) =>
          ∑ j ∈ Finset.range (k+1), (s^j) • Uc j w' v
        let dt := (kernelGauss φ t w) • (((-2)/t + φ w/t^2) • series t w +
          ∑ j ∈ Finset.range (k+1), ((j : ℝ) * t^(j-1)) • Uc j w v)
        let heat := fun s w' => kernelGauss φ s w' • series s w'
        let slice := fun x : E4Local => heat t (x,w.2)
        HasDerivAt (fun s => heat s w) dt t ∧
        dt + literalDirac Ac Bc G H (literalDirac Ac Bc G H slice) w.1 =
          (kernelGauss φ t w * t^k) • Lc k w v) →
    ∀ (Pr : E4Local → M) (Y : Set E4Local),
    (∀ y ∈ Y, Uc 0 (y,y) = Pr y) →
    (∀ j (w : ZLocal), w ∈ V → ∀ v : F, Pr w.1 (Uc j w v) = Uc j w v ∧
      Uc j w (Pr w.2 v) = Uc j w v) →
    patchConclusion Ac Bc G H φ χ k Uc Lc Pr Y K ε := by
  intro F M O hO Ac Bc G H hAc hBc hG hH c φ V K Bnd hV hVO hK hKV hBnd hφ ε hε hεφ
    χ hχ hSupp hUnit hConst Uc Lc hKS k hHeat Pr Y hKDiag hKProj
  have hU : ∀ j, ContDiffOn ℝ ∞ (Uc j) V := fun j => (hKS j).1
  have hL : ∀ j, ContDiffOn ℝ ∞ (Lc j) V := fun j => (hKS j).2
  run_tac do liftM (recordBoundary "CUTOFF_BEFORE_ACTUAL_B660")
  have hCut :=
    S4PhysicalGaussianCutoffResidual.actual_projected_gaussian_cutoff_has_exact_residual_and_exponential_annular_error
      n O hO Ac Bc G H hAc hBc hG hH c V K Bnd hV hVO hK hKV hBnd hφ ε hε hεφ
      χ hχ hSupp hUnit hConst Uc Lc hU hL k hHeat
  run_tac do liftM (recordBoundary "CUTOFF_AFTER_ACTUAL_B660")
  refine assemble_cutoff_patch hV hVO hK hKV hχ hSupp hφ hAc hBc hG hH
    hU hKDiag hKProj ?_ ?_
  · simpa only [φ, cutKernel, cutDerivative, rawKernel, poly, cutoffError, kernelGauss,
      literalDirac, literalAction, literalSymbol, direction, S4StereographicMetric.basis,
      sum_apply, smul_apply, add_apply] using
      hCut.2.2.1
  · simpa only [φ, cutoffError, rawKernel, poly, kernelGauss, literalDirac, literalAction,
      literalSymbol, direction, S4StereographicMetric.basis, sum_apply, smul_apply] using hCut.2.2.2

run_cmd recordBoundary "ISOLATED_ACTUAL_B660_CUTOFF_KERNEL_COMPLETE"

private abbrev PatchS4 := S4StereographicMetric.S4
private abbrev PatchF (n : ℕ) := EuclideanSpace ℂ (Fin (n+n))
private abbrev Rank8 := EuclideanSpace ℂ (Fin 8)

private def oldRadialWitness
    (n : ℕ) (O : Set E4Local) (p : E4Local → PatchS4) (normalValue : ZLocal → E5)
    (physicalRead : PatchS4 → E4Local) (aVol δ : E4Local → ℝ)
    (γP γM : Fin 4 → (Fin 2 × Fin 2) → E4Local → Spin)
    (Xi : PairLocal ≃ₗᵢ[ℂ] Rank8)
    (G : E4Local → PairLocal →L[ℂ] PatchF n) (H : E4Local → PatchF n →L[ℂ] PairLocal)
    (P : PatchS4 → PatchF n →L[ℂ] PatchF n) (y₀ : E4Local)
    (Xiₗ : PairLocal →L[ℂ] Rank8) (Xiᵢ : Rank8 →L[ℂ] PairLocal)
    (Dp : (E4Local → PatchF n) → E4Local → PatchF n)
    (φ : ZLocal → ℝ) (gauss : ℝ → ZLocal → ℝ) : Prop :=
        ∃ (r R : ℝ) (N : ZLocal → PatchS4),
          0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
          (∀ z : ZLocal, (N z : E5) = normalValue z) ∧
          let Ba := Metric.ball (0 : E4Local) r
          let Y := Metric.ball y₀ R
          let Ω := Ba ×ˢ Y
          let F := fun z : ZLocal => physicalRead (N z)
          let S := fun z : ZLocal => (F z, z.2)
          let V := S '' Ω
          IsOpen V ∧ ContDiffOn ℝ ∞ F Ω ∧
          V = {w : ZLocal | w.2 ∈ Y ∧ InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5) < r} ∧
          (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ p (F z) = N z ∧ φ (S z) = ‖z.1‖ ^ 2 / 4) ∧
          (∀ y ∈ Y, S (0, y) = (y, y)) ∧
          ∃ (Linv : ZLocal → ZLocal) (Γ : Fin 4 → ZLocal → (Rank8 →L[ℂ] Rank8)) (Pnorm : (ZLocal → (Rank8 →L[ℂ] Rank8)) → ZLocal → (Rank8 →L[ℂ] Rank8))
            (Rpar : ZLocal → (Rank8 →L[ℂ] Rank8)) (U : ℕ → ZLocal → (Rank8 →L[ℂ] Rank8)),
            ContDiffOn ℝ ∞ Linv V ∧
            (∀ z ∈ Ω, Linv (S z) = z) ∧
            (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) ∧
            (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) ∧
            (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) ∧
            (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : PairLocal,
              let v := WithLp.ofLp u
              let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4Local))
              Γ i z (Xi u) = Xi (WithLp.toLp 2
                (∑ k : Fin 4, h k • (∑ j : (Fin 2 × Fin 2), v.1 j • γP k j (F z)),
                 ∑ k : Fin 4, h k • (∑ j : (Fin 2 × Fin 2), v.2 j • γM k j (F z))))) ∧
            (∀ Q : ZLocal → (Rank8 →L[ℂ] Rank8), ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ (Pnorm Q) Ω) ∧
            ContDiffOn ℝ ∞ Rpar Ω ∧
            (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : (Rank8 →L[ℂ] Rank8)) ∧
              Rpar z * (Rpar z).adjoint = (1 : (Rank8 →L[ℂ] Rank8)) ∧
              fderiv ℝ Rpar z (z.1, (0 : E4Local)) =
                -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) ∧
            (∀ y ∈ Y, Rpar (0, y) = (1 : (Rank8 →L[ℂ] Rank8))) ∧
            (∀ j, ContDiffOn ℝ ∞ (U j) Ω) ∧
            (∀ z : ZLocal, U 0 z = aVol z.1 • Rpar z) ∧
            (∀ (j : ℕ) (z : ZLocal),
              U (j + 1) z = aVol z.1 • (Rpar z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
                ((Rpar (s • z.1, z.2)).adjoint *
                  (((aVol (s • z.1))⁻¹ : ℝ) • Pnorm (U j) (s • z.1, z.2)))))) ∧
            let T := fun (Q : ZLocal → (Rank8 →L[ℂ] Rank8)) (z : ZLocal) =>
              fderiv ℝ Q z (z.1, (0 : E4Local)) +
                (∑ i : Fin 4, z.1 i • Γ i z) * Q z + δ z.1 • Q z
            (∀ z ∈ Ω, T (U 0) z = 0) ∧
            (∀ (j : ℕ) z, z ∈ Ω →
              T (U (j + 1)) z + ((j + 1 : ℕ) : ℝ) • U (j + 1) z = -Pnorm (U j) z) ∧
            let kernel := fun (Q : ZLocal → (Rank8 →L[ℂ] Rank8)) (w : ZLocal) =>
              (G w.1).comp (Xiᵢ.comp ((Q (Linv w)).comp (Xiₗ.comp (H w.2))))
            (∀ j, ContDiffOn ℝ ∞ (kernel (U j)) V ∧
              ContDiffOn ℝ ∞ (kernel (Pnorm (U j))) V) ∧
            (∀ y ∈ Y, kernel (U 0) (y, y) = P (p y)) ∧
            (∀ (j : ℕ) (w : ZLocal), w ∈ V → ∀ v : (PatchF n),
              P (p w.1) (kernel (U j) w v) = kernel (U j) w v ∧
              kernel (U j) w (P (p w.2) v) = kernel (U j) w v) ∧
            (∀ (Q : ZLocal → (Rank8 →L[ℂ] Rank8)), ContDiffOn ℝ ∞ Q Ω → ∀ w ∈ V, ∀ v : (PatchF n),
              let column := fun x : E4Local => kernel Q (x, w.2) v
              Dp (Dp column) w.1 = kernel (Pnorm Q) w v) ∧
            ∀ (k : ℕ) (t : ℝ), 0 < t → ∀ w ∈ V, ∀ v : (PatchF n),
              let series := fun (s : ℝ) (w' : ZLocal) =>
                ∑ j ∈ Finset.range (k + 1), (s ^ j) • kernel (U j) w' v
              let dt := (gauss t w) •
                (((-2) / t + φ w / t ^ 2) • series t w +
                  ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • kernel (U j) w v)
              let heat := fun (s : ℝ) (w' : ZLocal) => gauss s w' • series s w'
              let slice := fun x : E4Local => heat t (x, w.2)
              HasDerivAt (fun s : ℝ => heat s w) dt t ∧
              dt + Dp (Dp slice) w.1 = (gauss t w * t ^ k) • kernel (Pnorm (U k)) w v

private def newRadialWitness
    (n : ℕ) (O : Set E4Local) (p : E4Local → PatchS4) (normalValue : ZLocal → E5)
    (physicalRead : PatchS4 → E4Local) (aVol δ : E4Local → ℝ)
    (γP γM : Fin 4 → (Fin 2 × Fin 2) → E4Local → Spin)
    (Xi : PairLocal ≃ₗᵢ[ℂ] Rank8)
    (Ac : Bool → Fin 4 → E4Local → SpinOp)
    (G : E4Local → PairLocal →L[ℂ] PatchF n) (H : E4Local → PatchF n →L[ℂ] PairLocal)
    (P : PatchS4 → PatchF n →L[ℂ] PatchF n) (y₀ : E4Local)
    (Xiₗ : PairLocal →L[ℂ] Rank8) (Xiᵢ : Rank8 →L[ℂ] PairLocal)
    (Dp : (E4Local → PatchF n) → E4Local → PatchF n)
    (φ : ZLocal → ℝ) (gauss : ℝ → ZLocal → ℝ) : Prop :=
        ∃ (r R : ℝ) (N : ZLocal → PatchS4),
          0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
          (∀ z : ZLocal, (N z : E5) = normalValue z) ∧
          let Ba := Metric.ball (0 : E4Local) r
          let Y := Metric.ball y₀ R
          let Ω := Ba ×ˢ Y
          let F := fun z : ZLocal => physicalRead (N z)
          let S := fun z : ZLocal => (F z, z.2)
          let V := S '' Ω
          IsOpen V ∧ ContDiffOn ℝ ∞ F Ω ∧
          V = {w : ZLocal | w.2 ∈ Y ∧ InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5) < r} ∧
          (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ p (F z) = N z ∧ φ (S z) = ‖z.1‖ ^ 2 / 4) ∧
          (∀ y ∈ Y, S (0, y) = (y, y)) ∧
          ∃ (Linv : ZLocal → ZLocal) (Γ : Fin 4 → ZLocal → (Rank8 →L[ℂ] Rank8)) (Pnorm : (ZLocal → (Rank8 →L[ℂ] Rank8)) → ZLocal → (Rank8 →L[ℂ] Rank8))
            (Rpar : ZLocal → (Rank8 →L[ℂ] Rank8)) (U : ℕ → ZLocal → (Rank8 →L[ℂ] Rank8)),
            ContDiffOn ℝ ∞ Linv V ∧
            (∀ z ∈ Ω, Linv (S z) = z) ∧
            (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) ∧
            (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) ∧
            (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) ∧
            (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : PairLocal,
              let v := WithLp.ofLp u
              let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4Local))
              Γ i z (Xi u) = Xi (WithLp.toLp 2
                (∑ k : Fin 4, h k • (∑ j : (Fin 2 × Fin 2), v.1 j • γP k j (F z)),
                 ∑ k : Fin 4, h k • (∑ j : (Fin 2 × Fin 2), v.2 j • γM k j (F z))))) ∧
            (∀ Q : ZLocal → (Rank8 →L[ℂ] Rank8), ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ (Pnorm Q) Ω) ∧
            ContDiffOn ℝ ∞ Rpar Ω ∧
            (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : (Rank8 →L[ℂ] Rank8)) ∧
              Rpar z * (Rpar z).adjoint = (1 : (Rank8 →L[ℂ] Rank8)) ∧
              fderiv ℝ Rpar z (z.1, (0 : E4Local)) =
                -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) ∧
            (∀ y ∈ Y, Rpar (0, y) = (1 : (Rank8 →L[ℂ] Rank8))) ∧
            (∀ j, ContDiffOn ℝ ∞ (U j) Ω) ∧
            (∀ z : ZLocal, U 0 z = aVol z.1 • Rpar z) ∧
            (∀ (j : ℕ) (z : ZLocal),
              U (j + 1) z = aVol z.1 • (Rpar z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
                ((Rpar (s • z.1, z.2)).adjoint *
                  (((aVol (s • z.1))⁻¹ : ℝ) • Pnorm (U j) (s • z.1, z.2)))))) ∧
            let T := fun (Q : ZLocal → (Rank8 →L[ℂ] Rank8)) (z : ZLocal) =>
              fderiv ℝ Q z (z.1, (0 : E4Local)) +
                (∑ i : Fin 4, z.1 i • Γ i z) * Q z + δ z.1 • Q z
            (∀ z ∈ Ω, T (U 0) z = 0) ∧
            (∀ (j : ℕ) z, z ∈ Ω →
              T (U (j + 1)) z + ((j + 1 : ℕ) : ℝ) • U (j + 1) z = -Pnorm (U j) z) ∧
            let kernel := fun (Q : ZLocal → (Rank8 →L[ℂ] Rank8)) (w : ZLocal) =>
              (G w.1).comp (Xiᵢ.comp ((Q (Linv w)).comp (Xiₗ.comp (H w.2))))
            (∀ j, ContDiffOn ℝ ∞ (kernel (U j)) V ∧
              ContDiffOn ℝ ∞ (kernel (Pnorm (U j))) V) ∧
            (∀ y ∈ Y, kernel (U 0) (y, y) = P (p y)) ∧
            (∀ (j : ℕ) (w : ZLocal), w ∈ V → ∀ v : (PatchF n),
              P (p w.1) (kernel (U j) w v) = kernel (U j) w v ∧
              kernel (U j) w (P (p w.2) v) = kernel (U j) w v) ∧
            (∀ (Q : ZLocal → (Rank8 →L[ℂ] Rank8)), ContDiffOn ℝ ∞ Q Ω → ∀ w ∈ V, ∀ v : (PatchF n),
              let column := fun x : E4Local => kernel Q (x, w.2) v
              Dp (Dp column) w.1 = kernel (Pnorm Q) w v) ∧
            (∀ (k : ℕ) (t : ℝ), 0 < t → ∀ w ∈ V, ∀ v : (PatchF n),
              let series := fun (s : ℝ) (w' : ZLocal) =>
                ∑ j ∈ Finset.range (k + 1), (s ^ j) • kernel (U j) w' v
              let dt := (gauss t w) •
                (((-2) / t + φ w / t ^ 2) • series t w +
                  ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • kernel (U j) w v)
              let heat := fun (s : ℝ) (w' : ZLocal) => gauss s w' • series s w'
              let slice := fun x : E4Local => heat t (x, w.2)
              HasDerivAt (fun s : ℝ => heat s w) dt t ∧
              dt + Dp (Dp slice) w.1 = (gauss t w * t ^ k) • kernel (Pnorm (U k)) w v) ∧
             IsOpen O ∧ V ⊆ O ×ˢ O ∧ ContDiffOn ℝ ∞ φ V ∧
             ∀ (K Bnd : Set ZLocal), IsCompact K → K ⊆ V → Bnd ⊆ K →
             ∀ (ε : ℝ), 0 < ε → (∀ w ∈ Bnd, ε ≤ φ w) →
             ∀ (χ : ZLocal → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
               (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) →
               (∀ w : ZLocal, w ∉ Bnd →
                 (fun x : E4Local => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)) →
             let M := (PatchF n) →L[ℂ] (PatchF n)
             let C₀ := fun (j : ℕ) (w : ZLocal) => χ w • kernel (U j) w
             let Ssym := fun (b : E4Local → ℝ) (x : E4Local) (v : (PatchF n)) =>
               let u := WithLp.ofLp (H x v)
               G x (WithLp.toLp 2
                 (∑ i : Fin 4, fderiv ℝ b x (S4StereographicMetric.basis i) • Ac true i x u.2,
                  ∑ i : Fin 4, fderiv ℝ b x (S4StereographicMetric.basis i) • Ac false i x u.1))
             ∀ k : ℕ,
             let series := fun (t : ℝ) (w : ZLocal) =>
               ∑ j ∈ Finset.range (k+1), (t ^ j) • kernel (U j) w
             let raw := fun (t : ℝ) (w : ZLocal) => gauss t w • series t w
             let Kχ := fun (t : ℝ) (w : ZLocal) => χ w • raw t w
             let dotχ := fun (t : ℝ) (w : ZLocal) => χ w • (gauss t w •
               (((-2) / t + φ w / t ^ 2) • series t w +
                 ∑ j ∈ Finset.range (k+1), ((j : ℝ) * t ^ (j-1)) • kernel (U j) w))
             let error := fun (t : ℝ) (w : ZLocal) (v : (PatchF n)) =>
               let b := fun x : E4Local => χ (x,w.2)
               let f := fun x : E4Local => raw t (x,w.2) v
               Ssym b w.1 (Dp f w.1) + Dp (fun x : E4Local => Ssym b x (f x)) w.1
             ∃ Rχ : ℝ → ZLocal → M,
               (∀ j, ContDiff ℝ ∞ (C₀ j)) ∧
               (∀ y ∈ Y, χ (y,y) = 1 → C₀ 0 (y,y) = P (p y)) ∧
               (∀ (t : ℝ), 0 < t → ∀ w ∉ K, Kχ t w = 0 ∧ dotχ t w = 0 ∧ Rχ t w = 0) ∧
               (∀ (t : ℝ), 0 < t → ContDiff ℝ ∞ (Kχ t)) ∧
               ContDiffOn ℝ ∞ (fun z : ℝ × ZLocal => Kχ z.1 z.2) (Ioi (0 : ℝ) ×ˢ Set.univ) ∧
               ContDiffOn ℝ ∞ (fun z : ℝ × ZLocal => Rχ z.1 z.2) (Ioi (0 : ℝ) ×ˢ Set.univ) ∧
               (∀ (t : ℝ), 0 < t → ∀ (w : ZLocal) (v : (PatchF n)),
                 P (p w.1) (Kχ t w v) = Kχ t w v ∧
                 Kχ t w (P (p w.2) v) = Kχ t w v ∧
                 HasDerivAt (fun s : ℝ => Kχ s w v) (dotχ t w v) t ∧
                 dotχ t w v + Dp (Dp (fun x : E4Local => Kχ t (x,w.2) v)) w.1 = Rχ t w v ∧
                 Rχ t w v = (χ w * (gauss t w * t ^ k)) • kernel (Pnorm (U k)) w v + error t w v) ∧
               ∃ C : ℝ, 0 ≤ C ∧
                 ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : ZLocal) (v : (PatchF n)),
                   ‖Kχ t w v‖ ≤ C * gauss t w * ‖v‖ ∧
                   ‖Kχ t w v - gauss t w • C₀ 0 w v‖ ≤ C * t * gauss t w * ‖v‖ ∧
                   ‖Rχ t w v‖ ≤ C * (gauss t w * t ^ k + (t ^ 3)⁻¹ * Real.exp (-ε / t)) * ‖v‖

set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
private theorem extend_radial_witness
    (n : ℕ) (O : Set E4Local) (c : Bool) (normalValue : ZLocal → E5)
    (physicalRead : PatchS4 → E4Local) (aVol δ : E4Local → ℝ)
    (γP γM : Fin 4 → (Fin 2 × Fin 2) → E4Local → Spin)
    (Xi : PairLocal ≃ₗᵢ[ℂ] Rank8)
    (Ac : Bool → Fin 4 → E4Local → SpinOp) (Bc : Bool → E4Local → SpinOp)
    (G : E4Local → PairLocal →L[ℂ] PatchF n) (H : E4Local → PatchF n →L[ℂ] PairLocal)
    (P : PatchS4 → PatchF n →L[ℂ] PatchF n) (y₀ : E4Local)
    (hO : IsOpen O)
    (hAc : ∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) (hBc : ∀ s, ContDiffOn ℝ ∞ (Bc s) O)
    (hG : ContDiffOn ℝ ∞ G O) (hH : ContDiffOn ℝ ∞ H O) :
    let p := sphereMap c
    let φ := fun w : ZLocal =>
      (InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5)) ^ 2 / 4
    let gauss := kernelGauss φ
    let Xiₗ := Xi.toContinuousLinearEquiv.toContinuousLinearMap
    let Xiᵢ := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let Dp := literalDirac Ac Bc G H
    (oldRadialWitness n O p normalValue physicalRead aVol δ γP γM Xi G H P y₀ Xiₗ Xiᵢ Dp φ gauss → newRadialWitness n O p normalValue physicalRead aVol δ γP γM Xi Ac G H P y₀ Xiₗ Xiᵢ Dp φ gauss) := by
  intro p φ gauss Xiₗ Xiᵢ Dp hOriginal
  unfold newRadialWitness
  run_tac do liftM (recordBoundary "WITNESS_BEFORE_OLD_FIELD_PROJECTIONS")
  unfold oldRadialWitness at hOriginal
  obtain ⟨r,R,N,hr,hrπ,hR,hN,hOriginal⟩ := hOriginal
  refine ⟨r,R,N,hr,hrπ,hR,hN,?_⟩
  intro Ba Y Ω F S V
  run_tac do liftM (recordBoundary "WITNESS_NORMAL_MAP_REPACKED")
  obtain ⟨hV,hFSmooth,hVCaps,hGeom,hDiagNormal,hOriginal⟩ := hOriginal
  refine ⟨hV,hFSmooth,hVCaps,hGeom,hDiagNormal,?_⟩
  obtain ⟨Linv,Γ,Pnorm,Rpar,U,hLinv,hIL,hIR,hΓ,hΓskew,hΓval,hPnorm,hRpar,hRparUnit,
    hRpar0,hU,hU0,hUSucc,hOriginal⟩ := hOriginal
  refine ⟨Linv,Γ,Pnorm,Rpar,U,hLinv,hIL,hIR,hΓ,hΓskew,hΓval,hPnorm,hRpar,hRparUnit,
    hRpar0,hU,hU0,hUSucc,?_⟩
  intro T
  run_tac do liftM (recordBoundary "WITNESS_ALL_RADIAL_COEFFICIENTS_REPACKED")
  obtain ⟨hT0,hTRec,hOriginal⟩ := hOriginal
  refine ⟨hT0,hTRec,?_⟩
  intro kernel
  run_tac do liftM (recordBoundary "WITNESS_RADIAL_TRANSPORT_READBACK_REPACKED")
  obtain ⟨hKS,hKDiag,hKProj,hSquare,hHeat⟩ := hOriginal
  refine ⟨hKS,hKDiag,hKProj,hSquare,hHeat,?_⟩
  run_tac do liftM (recordBoundary "SAME_NATIVE_B657_RADIAL_WITNESSES_AND_READBACKS")
  run_tac do liftM (recordBoundary "WITNESS_BEFORE_CHART_IMAGE")
  have hVO : V ⊆ O ×ˢ O := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := hw
    exact ⟨(hGeom z hz).1,(hGeom z hz).2.1⟩
  run_tac do liftM (recordBoundary "WITNESS_BEFORE_PHASE_TRANSFER")
  have hφ : ContDiffOn ℝ ∞ φ V := by
    have hNsq : ContDiff ℝ ∞ (fun z : ZLocal => ‖z.1‖ ^ 2 / (4:ℝ)) :=
      ((contDiff_norm_sq ℝ).comp contDiff_fst).div_const 4
    apply (hNsq.comp_contDiffOn hLinv).congr
    intro w hw
    obtain ⟨hz,hS,_⟩ := hIR w hw
    have hS' : S (Linv w) = w := hS
    calc
      φ w = φ (S (Linv w)) := (congrArg φ hS').symm
      _ = ‖(Linv w).1‖ ^ 2 / 4 := (hGeom (Linv w) hz).2.2.2
  run_tac do liftM (recordBoundary "WITNESS_AFTER_PHASE_TRANSFER")
  refine ⟨hO,hVO,hφ,?_⟩
  intro K Bnd hK hKV hBnd ε hε hεφ χ hχ hSupp hUnit hConst M C₀ Ssym k series raw Kχ dotχ error
  let Uc : ℕ → ZLocal → M := fun j => kernel (U j)
  let Lc : ℕ → ZLocal → M := fun j => kernel (Pnorm (U j))
  run_tac do liftM (recordBoundary "WITNESS_BEFORE_TYPED_CUTOFF_READBACKS")
  have hSmooth : ∀ j, ContDiffOn ℝ ∞ (Uc j) V ∧ ContDiffOn ℝ ∞ (Lc j) V := hKS
  have hDiag : ∀ y ∈ Y, Uc 0 (y,y) = P (p y) := hKDiag
  have hProj : ∀ j (w : ZLocal), w ∈ V → ∀ v : PatchF n,
      P (p w.1) (Uc j w v) = Uc j w v ∧ Uc j w (P (p w.2) v) = Uc j w v := hKProj
  run_tac do liftM (recordBoundary "WITNESS_BEFORE_CUTOFF_PREMISES")
  have hUncut : ∀ (t : ℝ), 0 < t → ∀ w ∈ V, ∀ v : PatchF n,
      let series := fun (s : ℝ) (w' : ZLocal) => ∑ j ∈ Finset.range (k+1), (s^j) • Uc j w' v
      let dt := (kernelGauss φ t w) • (((-2)/t + φ w/t^2) • series t w +
        ∑ j ∈ Finset.range (k+1), ((j : ℝ)*t^(j-1)) • Uc j w v)
      let heat := fun s w' => kernelGauss φ s w' • series s w'
      let slice := fun x : E4Local => heat t (x,w.2)
      HasDerivAt (fun s => heat s w) dt t ∧
        dt + literalDirac Ac Bc G H (literalDirac Ac Bc G H slice) w.1 =
          (kernelGauss φ t w * t^k) • Lc k w v := hHeat k
  run_tac do liftM (recordBoundary "WITNESS_EXACT_UNCUT_PREMISE_TYPED")
  change patchConclusion Ac Bc G H φ χ k Uc Lc (fun y => P (p y)) Y K ε
  run_tac do liftM (recordBoundary "WITNESS_AFTER_CUTOFF_TARGET")
  exact cutoff_from_original_B660 n O hO Ac Bc G H hAc hBc hG hH c V K Bnd
    hV hVO hK hKV hBnd hφ ε hε hεφ χ hχ hSupp hUnit hConst Uc Lc
    hSmooth k hUncut (fun y => P (p y)) Y hDiag hProj

run_cmd recordBoundary "ISOLATED_EXACT_RADIAL_WITNESS_KERNEL_COMPLETE"

set_option linter.unusedVariables false in
private def nativeOriginalBoundary : Prop :=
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
      let gauss := fun (t : ℝ) (w : Z) =>
        ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ w) / t)
      ∀ y₀ ∈ O,
        oldRadialWitness n O p normalValue physicalRead aVol δ γP γM Xi G H P y₀ Xiₗ Xiᵢ Dp φ gauss

set_option linter.unusedVariables false in
private def nativeExtendedBoundary : Prop :=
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
      let gauss := fun (t : ℝ) (w : Z) =>
        ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ w) / t)
      ∀ y₀ ∈ O,
        newRadialWitness n O p normalValue physicalRead aVol δ γP γM Xi Ac G H P y₀ Xiₗ Xiᵢ Dp φ gauss

run_cmd recordBoundary "NATIVE_BEFORE_POLYMORPHIC_B657_TYPE_CHECK"

set_option maxHeartbeats 4200000 in
private theorem exactOriginalParametrix : nativeOriginalBoundary.{u} :=
  @S4ActualJointGaussianParametrix.actual_round_joint_gaussian_parametrix_has_the_exact_finite_projected_residual.{u}

run_cmd recordBoundary "NATIVE_AFTER_POLYMORPHIC_B657_TYPE_CHECK"

run_cmd recordBoundary "SEPARATELY_CHECKED_NATIVE_B657_PARENT_READY"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
private theorem nativeCutoffProof : nativeExtendedBoundary.{u} := by
  unfold nativeExtendedBoundary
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
    hJP hJM hP hIPSm hIMSm hJPSm hJMSm a b c Uplus Uminus p O B C CM Pair Yvec gInv
    cp cm coordP coordM DP DM γP γM invP invM
    Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue
    act Dloc Dp F₈ M₈ idx Xi XiL XiI Z normRead normalValue physicalRead J aVol δ φ gauss y₀ hy₀
  run_tac do liftM (recordBoundary "NATIVE_BUNDLE_AND_LOCAL_CHART_PREFIX_READY")
  have hO : IsOpen O :=
    ((Bundle.Trivialization.open_baseSet (S4LocalTwistedCharts.plusChart a)).inter
      (Bundle.Trivialization.open_baseSet (S4LocalTwistedCharts.fundamentalChart E b))).inter
        ((Bundle.Trivialization.open_baseSet (S4LocalTwistedCharts.minusChart a)).inter
          (Bundle.Trivialization.open_baseSet (S4LocalTwistedCharts.fundamentalChart E b)))
      |>.preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  run_tac do liftM (recordBoundary "NATIVE_ACTUAL_CHART_OPEN_READY")
  have hOriginal :=
    exactOriginalParametrix E A hA hC hMetric n IP IM JP JM XiAmb P
      hJP hJM hP hIPSm hIMSm hJPSm hJMSm
      a b c Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue y₀ hy₀
  run_tac do liftM (recordBoundary "NATIVE_PRETYPED_B657_APPLICATION_READY")
  exact extend_radial_witness n O c normalValue physicalRead aVol δ γP γM Xi Ac Bc G H P y₀
    hO hAc hBc hG hH hOriginal

run_cmd recordBoundary "NATIVE_NORMALIZED_PROOF_KERNEL_COMPLETE"

theorem actual_native_radial_heat_family_produces_the_same_cutoff_patch_and_residual :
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
      let gauss := fun (t : ℝ) (w : Z) =>
        ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ w) / t)
      ∀ y₀ ∈ O,
        ∃ (r R : ℝ) (N : Z → S4),
          0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
          (∀ z : Z, (N z : E5) = normalValue z) ∧
          let Ba := Metric.ball (0 : E4) r
          let Y := Metric.ball y₀ R
          let Ω := Ba ×ˢ Y
          let F := fun z : Z => physicalRead (N z)
          let S := fun z : Z => (F z, z.2)
          let V := S '' Ω
          IsOpen V ∧ ContDiffOn ℝ ∞ F Ω ∧
          V = {w : Z | w.2 ∈ Y ∧ InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5) < r} ∧
          (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ p (F z) = N z ∧ φ (S z) = ‖z.1‖ ^ 2 / 4) ∧
          (∀ y ∈ Y, S (0, y) = (y, y)) ∧
          ∃ (Linv : Z → Z) (Γ : Fin 4 → Z → M₈) (Pnorm : (Z → M₈) → Z → M₈)
            (Rpar : Z → M₈) (U : ℕ → Z → M₈),
            ContDiffOn ℝ ∞ Linv V ∧
            (∀ z ∈ Ω, Linv (S z) = z) ∧
            (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) ∧
            (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) ∧
            (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) ∧
            (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : Pair,
              let v := WithLp.ofLp u
              let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4))
              Γ i z (Xi u) = Xi (WithLp.toLp 2
                (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
                 ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z))))) ∧
            (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ (Pnorm Q) Ω) ∧
            ContDiffOn ℝ ∞ Rpar Ω ∧
            (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧
              Rpar z * (Rpar z).adjoint = (1 : M₈) ∧
              fderiv ℝ Rpar z (z.1, (0 : E4)) =
                -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) ∧
            (∀ y ∈ Y, Rpar (0, y) = (1 : M₈)) ∧
            (∀ j, ContDiffOn ℝ ∞ (U j) Ω) ∧
            (∀ z : Z, U 0 z = aVol z.1 • Rpar z) ∧
            (∀ (j : ℕ) (z : Z),
              U (j + 1) z = aVol z.1 • (Rpar z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
                ((Rpar (s • z.1, z.2)).adjoint *
                  (((aVol (s • z.1))⁻¹ : ℝ) • Pnorm (U j) (s • z.1, z.2)))))) ∧
            let T := fun (Q : Z → M₈) (z : Z) =>
              fderiv ℝ Q z (z.1, (0 : E4)) +
                (∑ i : Fin 4, z.1 i • Γ i z) * Q z + δ z.1 • Q z
            (∀ z ∈ Ω, T (U 0) z = 0) ∧
            (∀ (j : ℕ) z, z ∈ Ω →
              T (U (j + 1)) z + ((j + 1 : ℕ) : ℝ) • U (j + 1) z = -Pnorm (U j) z) ∧
            let kernel := fun (Q : Z → M₈) (w : Z) =>
              (G w.1).comp (Xiᵢ.comp ((Q (Linv w)).comp (Xiₗ.comp (H w.2))))
            (∀ j, ContDiffOn ℝ ∞ (kernel (U j)) V ∧
              ContDiffOn ℝ ∞ (kernel (Pnorm (U j))) V) ∧
            (∀ y ∈ Y, kernel (U 0) (y, y) = P (p y)) ∧
            (∀ (j : ℕ) (w : Z), w ∈ V → ∀ v : Famb,
              P (p w.1) (kernel (U j) w v) = kernel (U j) w v ∧
              kernel (U j) w (P (p w.2) v) = kernel (U j) w v) ∧
            (∀ (Q : Z → M₈), ContDiffOn ℝ ∞ Q Ω → ∀ w ∈ V, ∀ v : Famb,
              let column := fun x : E4 => kernel Q (x, w.2) v
              Dp (Dp column) w.1 = kernel (Pnorm Q) w v) ∧
            (∀ (k : ℕ) (t : ℝ), 0 < t → ∀ w ∈ V, ∀ v : Famb,
              let series := fun (s : ℝ) (w' : Z) =>
                ∑ j ∈ Finset.range (k + 1), (s ^ j) • kernel (U j) w' v
              let dt := (gauss t w) •
                (((-2) / t + φ w / t ^ 2) • series t w +
                  ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • kernel (U j) w v)
              let heat := fun (s : ℝ) (w' : Z) => gauss s w' • series s w'
              let slice := fun x : E4 => heat t (x, w.2)
              HasDerivAt (fun s : ℝ => heat s w) dt t ∧
              dt + Dp (Dp slice) w.1 = (gauss t w * t ^ k) • kernel (Pnorm (U k)) w v) ∧
             IsOpen O ∧ V ⊆ O ×ˢ O ∧ ContDiffOn ℝ ∞ φ V ∧
             ∀ (K Bnd : Set Z), IsCompact K → K ⊆ V → Bnd ⊆ K →
             ∀ (ε : ℝ), 0 < ε → (∀ w ∈ Bnd, ε ≤ φ w) →
             ∀ (χ : Z → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
               (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) →
               (∀ w : Z, w ∉ Bnd →
                 (fun x : E4 => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)) →
             let M := Famb →L[ℂ] Famb
             let C₀ := fun (j : ℕ) (w : Z) => χ w • kernel (U j) w
             let Ssym := fun (b : E4 → ℝ) (x : E4) (v : Famb) =>
               let u := WithLp.ofLp (H x v)
               G x (WithLp.toLp 2
                 (∑ i : Fin 4, fderiv ℝ b x (S4StereographicMetric.basis i) • Ac true i x u.2,
                  ∑ i : Fin 4, fderiv ℝ b x (S4StereographicMetric.basis i) • Ac false i x u.1))
             ∀ k : ℕ,
             let series := fun (t : ℝ) (w : Z) =>
               ∑ j ∈ Finset.range (k+1), (t ^ j) • kernel (U j) w
             let raw := fun (t : ℝ) (w : Z) => gauss t w • series t w
             let Kχ := fun (t : ℝ) (w : Z) => χ w • raw t w
             let dotχ := fun (t : ℝ) (w : Z) => χ w • (gauss t w •
               (((-2) / t + φ w / t ^ 2) • series t w +
                 ∑ j ∈ Finset.range (k+1), ((j : ℝ) * t ^ (j-1)) • kernel (U j) w))
             let error := fun (t : ℝ) (w : Z) (v : Famb) =>
               let b := fun x : E4 => χ (x,w.2)
               let f := fun x : E4 => raw t (x,w.2) v
               Ssym b w.1 (Dp f w.1) + Dp (fun x : E4 => Ssym b x (f x)) w.1
             ∃ Rχ : ℝ → Z → M,
               (∀ j, ContDiff ℝ ∞ (C₀ j)) ∧
               (∀ y ∈ Y, χ (y,y) = 1 → C₀ 0 (y,y) = P (p y)) ∧
               (∀ (t : ℝ), 0 < t → ∀ w ∉ K, Kχ t w = 0 ∧ dotχ t w = 0 ∧ Rχ t w = 0) ∧
               (∀ (t : ℝ), 0 < t → ContDiff ℝ ∞ (Kχ t)) ∧
               ContDiffOn ℝ ∞ (fun z : ℝ × Z => Kχ z.1 z.2) (Ioi (0 : ℝ) ×ˢ Set.univ) ∧
               ContDiffOn ℝ ∞ (fun z : ℝ × Z => Rχ z.1 z.2) (Ioi (0 : ℝ) ×ˢ Set.univ) ∧
               (∀ (t : ℝ), 0 < t → ∀ (w : Z) (v : Famb),
                 P (p w.1) (Kχ t w v) = Kχ t w v ∧
                 Kχ t w (P (p w.2) v) = Kχ t w v ∧
                 HasDerivAt (fun s : ℝ => Kχ s w v) (dotχ t w v) t ∧
                 dotχ t w v + Dp (Dp (fun x : E4 => Kχ t (x,w.2) v)) w.1 = Rχ t w v ∧
                 Rχ t w v = (χ w * (gauss t w * t ^ k)) • kernel (Pnorm (U k)) w v + error t w v) ∧
               ∃ C : ℝ, 0 ≤ C ∧
                 ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : Z) (v : Famb),
                   ‖Kχ t w v‖ ≤ C * gauss t w * ‖v‖ ∧
                   ‖Kχ t w v - gauss t w • C₀ 0 w v‖ ≤ C * t * gauss t w * ‖v‖ ∧
                   ‖Rχ t w v‖ ≤ C * (gauss t w * t ^ k + (t ^ 3)⁻¹ * Real.exp (-ε / t)) * ‖v‖ := @nativeCutoffProof.{u}

run_cmd recordBoundary "PUBLIC_LITERAL_WRAPPER_KERNEL_COMPLETE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualPhysicalGaussianCutoffPatch
