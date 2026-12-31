import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicCovariantDerivatives
import KnotHolonomy.ProofExecution20261113.S4OriginalSpinRotationCovariant
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCoordinateCurvature
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
open Bundle Manifold
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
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
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4SameHeatFrameSplitsIntoAmbientSpinAndFundamentalConnection

universe u

private def recordBoundary (stage : String) : IO Unit := do
  IO.eprintln s!"B721:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Spin := EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)
private abbrev Gauge := EuclideanSpace ℂ (Fin 2)
private abbrev Index := Fin 2 × Fin 2
private abbrev Coord := EuclideanSpace ℂ Index
private abbrev PairCoord := WithLp 2 (Coord × Coord)
private abbrev Input := EuclideanSpace ℂ (Fin 8)
private abbrev Heat := EuclideanSpace ℂ ((Fin 2 ⊕ Fin 2) × Fin 2)

private def tensorRead (r : Spin ⊗[ℂ] Gauge →ₗ[ℂ] Heat) :
    Spin →L[ℝ] Gauge →L[ℝ] Heat :=
  (LinearMap.mk₂ ℝ (fun s t => r (s ⊗ₜ[ℂ] t))
    (fun s s' t => by rw [TensorProduct.add_tmul, map_add])
    (fun a s t => by
      rw [← TensorProduct.smul_tmul']
      exact (r.restrictScalars ℝ).map_smul a (s ⊗ₜ[ℂ] t))
    (fun s t t' => by rw [TensorProduct.tmul_add, map_add])
    (fun a s t => by
      rw [TensorProduct.tmul_smul]
      exact (r.restrictScalars ℝ).map_smul a (s ⊗ₜ[ℂ] t))).toContinuousBilinearMap

private theorem tensorRead_apply (r : Spin ⊗[ℂ] Gauge →ₗ[ℂ] Heat) (s : Spin) (t : Gauge) :
    tensorRead r s t = r (s ⊗ₜ[ℂ] t) :=
  rfl

private theorem tensorRead_smooth (r : Spin ⊗[ℂ] Gauge →ₗ[ℂ] Heat)
    {s : E4 → Spin} {t : E4 → Gauge} {O : Set E4}
    (hs : ContDiffOn ℝ ∞ s O) (ht : ContDiffOn ℝ ∞ t O) :
    ContDiffOn ℝ ∞ (fun x => r (s x ⊗ₜ[ℂ] t x)) O := by
  simpa only [Function.comp_apply, tensorRead_apply] using
    ((tensorRead r).contDiff.comp_contDiffOn hs).clm_apply ht

private theorem tensorRead_deriv (r : Spin ⊗[ℂ] Gauge →ₗ[ℂ] Heat)
    {s : E4 → Spin} {t : E4 → Gauge} {x : E4}
    (hs : DifferentiableAt ℝ s x) (ht : DifferentiableAt ℝ t x) (v : E4) :
    fderiv ℝ (fun y => r (s y ⊗ₜ[ℂ] t y)) x v =
      r ((fderiv ℝ s x v) ⊗ₜ[ℂ] t x) + r (s x ⊗ₜ[ℂ] (fderiv ℝ t x v)) := by
  have h := (tensorRead r).hasFDerivAt_of_bilinear hs.hasFDerivAt ht.hasFDerivAt
  have hEval := congrArg (fun L : E4 →L[ℝ] Heat => L v) h.fderiv
  change fderiv ℝ (fun y => r (s y ⊗ₜ[ℂ] t y)) x v =
    r (s x ⊗ₜ[ℂ] (fderiv ℝ t x v)) + r ((fderiv ℝ s x v) ⊗ₜ[ℂ] t x) at hEval
  rwa [add_comm] at hEval

private def synth {F : Type*} [AddCommGroup F] [Module ℂ F] (v : Index → F) : Coord →ₗ[ℂ] F where
  toFun z := ∑ i, z i • v i
  map_add' z w := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a z := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private theorem synth_apply {F : Type*} [AddCommGroup F] [Module ℂ F]
    (v : Index → F) (z : Coord) : synth v z = ∑ i, z i • v i := rfl

private def synthesisCLM (v : Index → Heat) : Coord →L[ℂ] Heat :=
  ∑ i, (EuclideanSpace.proj i : Coord →L[ℂ] ℂ).smulRight (v i)

private theorem synthesisCLM_value (v : Index → Heat) (z : Coord) :
    synthesisCLM v z = synth v z := by
  simp only [synthesisCLM, synth_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

private def frameMap (Xi : PairCoord ≃ₗᵢ[ℂ] Input)
    (P M : Index → E4 → Heat) (x : E4) : Input →L[ℂ] Heat :=
  let Xinv := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
  (synthesisCLM (fun j => P j x)).comp ((WithLp.fstL 2 ℂ Coord Coord).comp Xinv) +
    (synthesisCLM (fun j => M j x)).comp ((WithLp.sndL 2 ℂ Coord Coord).comp Xinv)

private theorem frame_value (Xi : PairCoord ≃ₗᵢ[ℂ] Input) (P M : Index → E4 → Heat)
    (x : E4) (z w : Coord) :
    frameMap Xi P M x (Xi (WithLp.toLp 2 (z,w))) =
      synth (fun j => P j x) z + synth (fun j => M j x) w := by
  unfold frameMap
  change synthesisCLM (fun j => P j x) (WithLp.ofLp (Xi.symm (Xi (WithLp.toLp 2 (z,w))))).1 +
    synthesisCLM (fun j => M j x) (WithLp.ofLp (Xi.symm (Xi (WithLp.toLp 2 (z,w))))).2 = _
  rw [Xi.symm_apply_apply]
  exact congrArg₂ (· + ·) (synthesisCLM_value _ _) (synthesisCLM_value _ _)

private theorem frame_smooth (Xi : PairCoord ≃ₗᵢ[ℂ] Input) (P M : Index → E4 → Heat)
    {O : Set E4} (hP : ∀ j, ContDiffOn ℝ ∞ (P j) O) (hM : ∀ j, ContDiffOn ℝ ∞ (M j) O) :
    ContDiffOn ℝ ∞ (frameMap Xi P M) O := by
  let Xinv := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have one_side (V : Index → E4 → Heat) (hV : ∀ j, ContDiffOn ℝ ∞ (V j) O)
      (L : Input →L[ℂ] Coord) :
      ContDiffOn ℝ ∞ (fun x => (synthesisCLM (fun j => V j x)).comp L) O := by
    have hs : ContDiffOn ℝ ∞ (fun x => synthesisCLM (fun j => V j x)) O := by
      apply ContDiffOn.sum
      intro j _
      exact (((ContinuousLinearMap.smulRightL ℂ Coord Heat
        (EuclideanSpace.proj j)).restrictScalars ℝ).contDiff.comp_contDiffOn (hV j))
    exact ((ContinuousLinearMap.compL ℂ Input Coord Heat).flip L |>.restrictScalars ℝ).contDiff.comp_contDiffOn hs
  exact (one_side P hP ((WithLp.fstL 2 ℂ Coord Coord).comp Xinv)).add
    (one_side M hM ((WithLp.sndL 2 ℂ Coord Coord).comp Xinv))

private theorem frame_deriv (Xi : PairCoord ≃ₗᵢ[ℂ] Input) (P M : Index → E4 → Heat)
    {O : Set E4} (hO : IsOpen O)
    (hP : ∀ j, ContDiffOn ℝ ∞ (P j) O) (hM : ∀ j, ContDiffOn ℝ ∞ (M j) O)
    {x : E4} (hx : x ∈ O) (v : E4) (z w : Coord) :
    (fderiv ℝ (frameMap Xi P M) x v) (Xi (WithLp.toLp 2 (z,w))) =
      (∑ j, z j • fderiv ℝ (P j) x v) + ∑ j, w j • fderiv ℝ (M j) x v := by
  let y := Xi (WithLp.toLp 2 (z,w))
  let L : (Input →L[ℂ] Heat) →L[ℝ] Heat := (ContinuousLinearMap.apply ℂ Heat y).restrictScalars ℝ
  have hJ := ((frame_smooth Xi P M hP hM x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hEval := congrArg (fun K : E4 →L[ℝ] Heat => K v)
    ((L.hasFDerivAt.comp x hJ.hasFDerivAt).fderiv)
  have hFun : L ∘ frameMap Xi P M = fun q =>
      (∑ j, z j • P j q) + ∑ j, w j • M j q := by
    funext q
    exact frame_value Xi P M q z w
  rw [hFun] at hEval
  have hd (V : Index → E4 → Heat) (hV : ∀ j, ContDiffOn ℝ ∞ (V j) O)
      (a : Coord) (j : Index) : DifferentiableAt ℝ (fun q => a j • V j q) x :=
    (((hV j x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).const_smul (a j)
  have hs (V : Index → E4 → Heat) (hV : ∀ j, ContDiffOn ℝ ∞ (V j) O) (a : Coord) :
      fderiv ℝ (fun q => ∑ j, a j • V j q) x v = ∑ j, a j • fderiv ℝ (V j) x v := by
    rw [fderiv_fun_sum (fun j _ => hd V hV a j), sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_const_smul (((hV j x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)),
      smul_apply]
  have hSP : DifferentiableAt ℝ (fun q => ∑ j, z j • P j q) x :=
    DifferentiableAt.fun_sum (fun j _ => hd P hP z j)
  have hSM : DifferentiableAt ℝ (fun q => ∑ j, w j • M j q) x :=
    DifferentiableAt.fun_sum (fun j _ => hd M hM w j)
  rw [fderiv_fun_add hSP hSM, add_apply, hs P hP z, hs M hM w] at hEval
  exact hEval.symm

private theorem frame_equation (Xi : PairCoord ≃ₗᵢ[ℂ] Input) (P M : Index → E4 → Heat)
    {O : Set E4} (hO : IsOpen O)
    (hP : ∀ j, ContDiffOn ℝ ∞ (P j) O) (hM : ∀ j, ContDiffOn ℝ ∞ (M j) O)
    (x : E4) (hx : x ∈ O) (v : E4) (z w : Coord) (L : Heat →ₗ[ℂ] Heat)
    (rP rM : Index → Coord)
    (pEq : ∀ j, fderiv ℝ (P j) x v + L (P j x) = synth (fun k => P k x) (rP j))
    (mEq : ∀ j, fderiv ℝ (M j) x v + L (M j x) = synth (fun k => M k x) (rM j)) :
    (fderiv ℝ (frameMap Xi P M) x v) (Xi (WithLp.toLp 2 (z,w))) +
        L (frameMap Xi P M x (Xi (WithLp.toLp 2 (z,w)))) =
      frameMap Xi P M x (Xi (WithLp.toLp 2 (∑ j, z j • rP j, ∑ j, w j • rM j))) := by
  rw [frame_deriv Xi P M hO hP hM hx, frame_value, frame_value, map_add, map_sum, map_sum]
  have gather (V : Index → E4 → Heat) (r : Index → Coord) (a : Coord)
      (h : ∀ j, fderiv ℝ (V j) x v + L (V j x) = synth (fun k => V k x) (r j)) :
      (∑ j, a j • fderiv ℝ (V j) x v) + L (synth (fun k => V k x) a) =
        ∑ j, synth (fun k => V k x) (a j • r j) := by
    simp only [synth_apply (z := a), map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, h]
  calc
    _ = ((∑ j, z j • fderiv ℝ (P j) x v) + L (synth (fun k => P k x) z)) +
          ((∑ j, w j • fderiv ℝ (M j) x v) + L (synth (fun k => M k x) w)) := by abel
    _ = _ := by rw [gather P rP z pEq, gather M rM w mEq]

private theorem tensor_action_eval
    (r : Spin ⊗[ℂ] Gauge ≃ₗ[ℂ] Heat)
    (L : Spin →ₗ[ℂ] Spin) (K : Gauge →ₗ[ℂ] Gauge) (s : Spin) (t : Gauge) :
    r.toLinearMap
      (((TensorProduct.map L LinearMap.id) + (TensorProduct.map LinearMap.id K)).comp
        r.symm.toLinearMap (r (s ⊗ₜ[ℂ] t))) =
      r (L s ⊗ₜ[ℂ] t) + r (s ⊗ₜ[ℂ] K t) := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add]

run_cmd recordBoundary "SMOOTH_FINITE_FRAME_AND_TRUE_EVALUATED_DERIVATIVE"

private theorem pulled_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : Bool) (f : Sphere → F) (x v : E4)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ,F) f (S4StereographicMetric.sphereMap c x)) :
    fderiv ℝ (f ∘ S4StereographicMetric.sphereMap c) x v =
      mvfderiv (𝓡 4) f (S4StereographicMetric.sphereMap c x)
        (S4StereographicMetric.nativeTangent c x v) := by
  have hN := (S4StereographicMetric.sphereMap_smooth c ∞).mdifferentiableAt (x := x) (by simp)
  have h := mvfderiv_comp_apply (I := 𝓘(ℝ,E4)) (I' := (𝓡 4)) x hf hN
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  rw [mvfderiv_eq_fderiv] at h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, S4StereographicMetric.nativeTangent] using h

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_two_chiral_heat_frames_have_the_same_ambient_connection :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
  ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
  ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
    A (fun q => f q • s q) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
∀ (a b : S4StereographicMetric.S4) (c : Bool),
let p := S4StereographicMetric.sphereMap c;
let O := p ⁻¹' (S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.minusBase E a b);
let B := Fin 2 × Fin 2;
let I := (Fin 2 ⊕ Fin 2) × Fin 2;
let C := EuclideanSpace ℂ B;
let Pair := WithLp 2 (C × C);
let F₈ := EuclideanSpace ℂ (Fin 8);
let H := EuclideanSpace ℂ I;
let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
  (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)));
let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx);
let e := S4LocalTwistedCharts.fundamentalChart E b;
let phi := fun (q : S4StereographicMetric.S4) => (e.continuousLinearMapAt ℂ q).toLinearMap;
let V := H4 ⊗[ℂ] ASDSectors.SU2Model;
let tBasis : Basis I ℂ V := (EuclideanSpace.basisFun (Fin 2 ⊕ Fin 2) ℂ).toBasis.tensorProduct
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis;
let hBasis := (EuclideanSpace.basisFun I ℂ).toBasis;
let rT : V ≃ₗ[ℂ] H := tBasis.equiv hBasis (Equiv.refl I);
let eP := fun (q : S4StereographicMetric.S4) =>
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus q)).subtype (phi q);
let eM := fun (q : S4StereographicMetric.S4) =>
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus q)).subtype (phi q);
let cp := fun (j : B) (q : S4StereographicMetric.S4) =>
  ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q);
let cm := fun (j : B) (q : S4StereographicMetric.S4) =>
  ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q);
let rdP := fun (q : S4StereographicMetric.S4) (z : TwistedPlus E q) =>
  (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C);
let rdM := fun (q : S4StereographicMetric.S4) (z : TwistedMinus E q) =>
  (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C);
let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let tV := fun (x u : E4) => S4StereographicMetric.nativeTangent c x u;
let lambdaS := fun (x u : E4) => S4GrassmannConnection.connectionForm (p x) (tV x u);
let lambdaG := fun (x u : E4) => S4FundamentalConnectionCoordinates.fundamentalGamma E A b (p x) (tV x u);
let lambda := fun (x u : E4) =>
  rT.toLinearMap.comp
    (((TensorProduct.map (Matrix.toEuclideanLin (lambdaS x u)) LinearMap.id) +
      (TensorProduct.map LinearMap.id (S4NativeSpinBundles.matrixActionComplex (lambdaG x u)).toLinearMap)).comp
      rT.symm.toLinearMap);
let gamma := fun (x u : E4) (z w : C) =>
  Xi (WithLp.toLp 2
    (∑ j : B, z j • rdP (p x) (DP (cp j) (p x) (tV x u)),
     ∑ j : B, w j • rdM (p x) (DM (cm j) (p x) (tV x u))));
∃ J : E4 → F₈ →L[ℂ] H,
  ContDiffOn ℝ ∞ J O ∧
  (∀ x ∈ O, ∀ z w : C,
    J x (Xi (WithLp.toLp 2 (z,w))) = rT
      (eP (p x) (∑ j : B, z j • cp j (p x)) + eM (p x) (∑ j : B, w j • cm j (p x)))) ∧
  ∀ x ∈ O, ∀ (u : E4) (z w : C),
    (fderiv ℝ J x u) (Xi (WithLp.toLp 2 (z,w))) +
        lambda x u (J x (Xi (WithLp.toLp 2 (z,w)))) =
      J x (gamma x u z w) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro _hA hC a b c p O B I C Pair F₈ H idx Xi e phi V tBasis hBasis rT eP eM cp cm
    rdP rdM DP DM tV lambdaS lambdaG lambda gamma
  let U := S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.minusBase E a b
  have hU : IsOpen U :=
    (S4LocalTwistedCharts.plus_base_open E a b).inter (S4LocalTwistedCharts.minus_base_open E a b)
  have hN := S4StereographicMetric.sphereMap_smooth c ∞
  have hO : IsOpen O := hU.preimage hN.continuous
  have hpMaps : MapsTo p O U := fun _ hx => hx
  have hSubG : U ⊆ e.baseSet := fun _ hq => hq.1.2
  let g (j : Fin 2) (q : Sphere) := S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j q
  let sP (j : Fin 2) (q : Sphere) :=
    (S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j)
  let sM (j : Fin 2) (q : Sphere) :=
    (S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j)
  let aP (j : Fin 2) (q : Sphere) : Spin := sP j q
  let aM (j : Fin 2) (q : Sphere) : Spin := sM j q
  let kG (j : Fin 2) (q : Sphere) : Gauge := phi q (g j q)
  have hG (j : Fin 2) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Gauge)) ∞
      (fun q : Sphere => Bundle.TotalSpace.mk' Gauge q (g j q)) e.baseSet :=
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns_spec E b).1 j
  have hSP (j : Fin 2) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q : Sphere => Bundle.TotalSpace.mk' H2 q (sP j q)) U :=
    ((S4NativeSpinUnitaryColumnsNamespaced.plus_chart_unitary_columns a).1 j).mono
      (fun _ hq => hq.1.1)
  have hSM (j : Fin 2) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,H2)) ∞
      (fun q : Sphere => Bundle.TotalSpace.mk' H2 q (sM j q)) U :=
    ((S4NativeSpinUnitaryColumnsNamespaced.minus_chart_unitary_columns a).1 j).mono
      (fun _ hq => hq.2.1)
  have haP (j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ,Spin) ∞ (aP j) U := by
    simpa only [aP, S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using
      (contMDiff_snd.comp_contMDiffOn
        (S4NativeSpinBundles.nativePlus_embedding_smooth.comp_contMDiffOn (hSP j)))
  have haM (j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ,Spin) ∞ (aM j) U := by
    simpa only [aM, S4NativeSpinBundles.nativeEmbedding, Function.comp_def] using
      (contMDiff_snd.comp_contMDiffOn
        (S4NativeSpinBundles.nativeMinus_embedding_smooth.comp_contMDiffOn (hSM j)))
  have hkG (j : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ,Gauge) ∞ (kG j) e.baseSet := by
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    have hs := (e.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞) (s := g j) hq).mp
      ((hG j q hq).contMDiffAt (e.open_baseSet.mem_nhds hq))
    apply hs.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℂ hy (g j y)
  let sp (j : Fin 2) : E4 → Spin := aP j ∘ p
  let sm (j : Fin 2) : E4 → Spin := aM j ∘ p
  let tg (j : Fin 2) : E4 → Gauge := kG j ∘ p
  have spSmooth (j : Fin 2) : ContDiffOn ℝ ∞ (sp j) O :=
    ((haP j).comp hN.contMDiffOn hpMaps).contDiffOn
  have smSmooth (j : Fin 2) : ContDiffOn ℝ ∞ (sm j) O :=
    ((haM j).comp hN.contMDiffOn hpMaps).contDiffOn
  have hpGauge : MapsTo p O e.baseSet := fun _ hx => hSubG (hpMaps hx)
  have tgSmooth (j : Fin 2) : ContDiffOn ℝ ∞ (tg j) O :=
    ((hkG j).comp hN.contMDiffOn hpGauge).contDiffOn
  let P (j : Index) (x : E4) := rT (sp j.1 x ⊗ₜ[ℂ] tg j.2 x)
  let M (j : Index) (x : E4) := rT (sm j.1 x ⊗ₜ[ℂ] tg j.2 x)
  have hP (j : Index) : ContDiffOn ℝ ∞ (P j) O :=
    tensorRead_smooth rT.toLinearMap (spSmooth j.1) (tgSmooth j.2)
  have hM (j : Index) : ContDiffOn ℝ ∞ (M j) O :=
    tensorRead_smooth rT.toLinearMap (smSmooth j.1) (tgSmooth j.2)
  have hValP (j : Index) (x : E4) : P j x = rT (eP (p x) (cp j (p x))) := by
    unfold P
    symm
    change rT (TensorProduct.map
      (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus (p x))).subtype
      (phi (p x)) (sP j.1 (p x) ⊗ₜ[ℂ] g j.2 (p x))) = _
    rw [TensorProduct.map_tmul] <;> rfl
  have hValM (j : Index) (x : E4) : M j x = rT (eM (p x) (cm j (p x))) := by
    unfold M
    symm
    change rT (TensorProduct.map
      (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus (p x))).subtype
      (phi (p x)) (sM j.1 (p x) ⊗ₜ[ℂ] g j.2 (p x))) = _
    rw [TensorProduct.map_tmul] <;> rfl
  run_tac do liftM (recordBoundary "SAME_CHIRAL_COLUMNS_AND_NONCONSTANT_GAUGE_READ_SMOOTH")
  have hLambda (x v : E4) (s : Spin) (t : Gauge) :
      lambda x v (rT (s ⊗ₜ[ℂ] t)) =
        rT ((S4GrassmannConnection.act (lambdaS x v) s) ⊗ₜ[ℂ] t) +
          rT (s ⊗ₜ[ℂ] S4NativeSpinBundles.matrixActionComplex (lambdaG x v) t) := by
    exact tensor_action_eval rT (Matrix.toEuclideanLin (lambdaS x v))
      (S4NativeSpinBundles.matrixActionComplex (lambdaG x v)).toLinearMap s t
  have hGauge (x : E4) (hx : x ∈ O) (v : E4) (j : Fin 2) :
      phi (p x) (A (g j) (p x) (tV x v)) =
        fderiv ℝ (tg j) x v + S4NativeSpinBundles.matrixActionComplex (lambdaG x v) (tg j x) := by
    have hb : p x ∈ e.baseSet := hSubG (hpMaps hx)
    have hdiff : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Gauge) (kG j) (p x) :=
      (((hkG j) (p x) hb).contMDiffAt (e.open_baseSet.mem_nhds hb)).mdifferentiableAt (by simp)
    have hd : fderiv ℝ (tg j) x v = mvfderiv (𝓡 4) (kG j) (p x) (tV x v) :=
      pulled_derivative c (kG j) x v hdiff
    have h := S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion
      E A hC b e.baseSet e.open_baseSet (Set.Subset.rfl) (g j) (hG j) (p x) hb (tV x v)
    change phi (p x) (A (g j) (p x) (tV x v)) =
      mvfderiv (𝓡 4) (kG j) (p x) (tV x v) +
        S4NativeSpinBundles.matrixActionComplex (lambdaG x v) (tg j x) at h
    rw [← hd] at h
    exact h
  have hSpinP (x : E4) (hx : x ∈ O) (v : E4) (j : Fin 2) :
      (S4NativeSpinCovariantDerivative.spinConnectionPlus (sP j) (p x) (tV x v) : Spin) =
        fderiv ℝ (sp j) x v + S4GrassmannConnection.act (lambdaS x v) (sp j x) := by
    have hq : p x ∈ U := hpMaps hx
    have hNative := (((hSP j) (p x) hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
    have ha := (((haP j) (p x) hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
    have hd : fderiv ℝ (sp j) x v = mvfderiv (𝓡 4) (aP j) (p x) (tV x v) :=
      pulled_derivative c (aP j) x v ha
    have h := S4NativeSpinCovariantDerivative.native_spin_local_agreement.1
      (sP j) (p x) hNative (tV x v)
    change _ = mvfderiv (𝓡 4) (aP j) (p x) (tV x v) +
      S4GrassmannConnection.act (lambdaS x v) (sp j x) at h
    rw [← hd] at h
    exact h
  have hEmbeddedP (x : E4) (hx : x ∈ O) (v : E4) (j : Index) :
      fderiv ℝ (P j) x v + lambda x v (P j x) =
        rT (eP (p x) (DP (cp j) (p x) (tV x v))) := by
    have hq : p x ∈ U := hpMaps hx
    have hs := ((spSmooth j.1 x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have ht := ((tgSmooth j.2 x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have hd : fderiv ℝ (P j) x v =
        rT ((fderiv ℝ (sp j.1) x v) ⊗ₜ[ℂ] tg j.2 x) +
          rT (sp j.1 x ⊗ₜ[ℂ] (fderiv ℝ (tg j.2) x v)) :=
      tensorRead_deriv rT.toLinearMap hs ht v
    have hL : lambda x v (P j x) =
        rT ((S4GrassmannConnection.act (lambdaS x v) (sp j.1 x)) ⊗ₜ[ℂ] tg j.2 x) +
          rT (sp j.1 x ⊗ₜ[ℂ] S4NativeSpinBundles.matrixActionComplex (lambdaG x v) (tg j.2 x)) :=
      hLambda x v (sp j.1 x) (tg j.2 x)
    have hProd := S4TwistedCovariantDerivative.tensor_connection_actual_decomposable.1
      E A hC U hU (sP j.1) (g j.2) (hSP j.1) ((hG j.2).mono hSubG) (p x) hq (tV x v)
    change DP (cp j) (p x) (tV x v) = _ at hProd
    calc
      _ = _ := congrArg₂ (· + ·) hd hL
      _ = _ := by
        rw [hProd]
        simp only [eP, map_add, TensorProduct.map_tmul]
        change _ = rT ((S4NativeSpinCovariantDerivative.spinConnectionPlus
            (sP j.1) (p x) (tV x v) : Spin) ⊗ₜ[ℂ] tg j.2 x) +
          rT (sp j.1 x ⊗ₜ[ℂ] phi (p x) (A (g j.2) (p x) (tV x v)))
        rw [hSpinP x hx v j.1, hGauge x hx v j.2]
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
        abel
  have hRowP (x : E4) (hx : x ∈ O) (v : E4) (j : Index) :
      fderiv ℝ (P j) x v + lambda x v (P j x) =
        synth (fun k => P k x) (rdP (p x) (DP (cp j) (p x) (tV x v))) := by
    let Z := DP (cp j) (p x) (tV x v)
    have hRec : (∑ k : Index, inner ℂ (cp k (p x)) Z • cp k (p x)) = Z :=
      (((S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2
        (p x) (hpMaps hx).1).2 Z).1
    rw [hEmbeddedP x hx v j]
    change rT (eP (p x) Z) = ∑ k : Index, inner ℂ (cp k (p x)) Z • P k x
    calc
      _ = rT (eP (p x) (∑ k : Index, inner ℂ (cp k (p x)) Z • cp k (p x))) :=
        (congrArg (fun w => rT (eP (p x) w)) hRec).symm
      _ = _ := by simp only [hValP, map_sum, map_smul]
  have hSpinM (x : E4) (hx : x ∈ O) (v : E4) (j : Fin 2) :
      (S4NativeSpinCovariantDerivative.spinConnectionMinus (sM j) (p x) (tV x v) : Spin) =
        fderiv ℝ (sm j) x v + S4GrassmannConnection.act (lambdaS x v) (sm j x) := by
    have hq : p x ∈ U := hpMaps hx
    have hNative := (((hSM j) (p x) hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
    have ha := (((haM j) (p x) hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
    have hd : fderiv ℝ (sm j) x v = mvfderiv (𝓡 4) (aM j) (p x) (tV x v) :=
      pulled_derivative c (aM j) x v ha
    have h := S4NativeSpinCovariantDerivative.native_spin_local_agreement.2
      (sM j) (p x) hNative (tV x v)
    change _ = mvfderiv (𝓡 4) (aM j) (p x) (tV x v) +
      S4GrassmannConnection.act (lambdaS x v) (sm j x) at h
    rw [← hd] at h
    exact h
  have hEmbeddedM (x : E4) (hx : x ∈ O) (v : E4) (j : Index) :
      fderiv ℝ (M j) x v + lambda x v (M j x) =
        rT (eM (p x) (DM (cm j) (p x) (tV x v))) := by
    have hq : p x ∈ U := hpMaps hx
    have hs := ((smSmooth j.1 x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have ht := ((tgSmooth j.2 x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have hd : fderiv ℝ (M j) x v =
        rT ((fderiv ℝ (sm j.1) x v) ⊗ₜ[ℂ] tg j.2 x) +
          rT (sm j.1 x ⊗ₜ[ℂ] (fderiv ℝ (tg j.2) x v)) :=
      tensorRead_deriv rT.toLinearMap hs ht v
    have hL : lambda x v (M j x) =
        rT ((S4GrassmannConnection.act (lambdaS x v) (sm j.1 x)) ⊗ₜ[ℂ] tg j.2 x) +
          rT (sm j.1 x ⊗ₜ[ℂ] S4NativeSpinBundles.matrixActionComplex (lambdaG x v) (tg j.2 x)) :=
      hLambda x v (sm j.1 x) (tg j.2 x)
    have hProd := S4TwistedCovariantDerivative.tensor_connection_actual_decomposable.2
      E A hC U hU (sM j.1) (g j.2) (hSM j.1) ((hG j.2).mono hSubG) (p x) hq (tV x v)
    change DM (cm j) (p x) (tV x v) = _ at hProd
    calc
      _ = _ := congrArg₂ (· + ·) hd hL
      _ = _ := by
        rw [hProd]
        simp only [eM, map_add, TensorProduct.map_tmul]
        change _ = rT ((S4NativeSpinCovariantDerivative.spinConnectionMinus
            (sM j.1) (p x) (tV x v) : Spin) ⊗ₜ[ℂ] tg j.2 x) +
          rT (sm j.1 x ⊗ₜ[ℂ] phi (p x) (A (g j.2) (p x) (tV x v)))
        rw [hSpinM x hx v j.1, hGauge x hx v j.2]
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
        abel
  have hRowM (x : E4) (hx : x ∈ O) (v : E4) (j : Index) :
      fderiv ℝ (M j) x v + lambda x v (M j x) =
        synth (fun k => M k x) (rdM (p x) (DM (cm j) (p x) (tV x v))) := by
    let Z := DM (cm j) (p x) (tV x v)
    have hRec : (∑ k : Index, inner ℂ (cm k (p x)) Z • cm k (p x)) = Z :=
      (((S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2
        (p x) (hpMaps hx).2).2 Z).1
    rw [hEmbeddedM x hx v j]
    change rT (eM (p x) Z) = ∑ k : Index, inner ℂ (cm k (p x)) Z • M k x
    calc
      _ = rT (eM (p x) (∑ k : Index, inner ℂ (cm k (p x)) Z • cm k (p x))) :=
        (congrArg (fun w => rT (eM (p x) w)) hRec).symm
      _ = _ := by simp only [hValM, map_sum, map_smul]
  let J := frameMap Xi P M
  refine ⟨J, frame_smooth Xi P M hP hM, ?_, ?_⟩
  · intro x _hx z w
    change frameMap Xi P M x (Xi (WithLp.toLp 2 (z,w))) = _
    rw [frame_value]
    simp only [synth_apply, hValP, hValM, map_sum, map_add, map_smul]
    rfl
  · intro x hx v z w
    exact frame_equation Xi P M hO hP hM x hx v z w (lambda x v)
      (fun j => rdP (p x) (DP (cp j) (p x) (tV x v)))
      (fun j => rdM (p x) (DM (cm j) (p x) (tV x v)))
      (hRowP x hx v) (hRowM x hx v)

run_cmd recordBoundary "EXACT_ORIGINAL_HEAT_FRAME_AND_AMBIENT_CONNECTION"

end KnotHolonomy.ProofExecution20261113.S4SameHeatFrameSplitsIntoAmbientSpinAndFundamentalConnection
