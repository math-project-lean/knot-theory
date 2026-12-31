import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import KnotHolonomy.ProofExecution20261113.ModelFourLieBracketDifferentiation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4TwistedDifferentialCurvatureLinearity

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4StereographicMetric

private abbrev S4 := S4StereographicMetric.S4

universe u

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B185:{stage}:NOT_PASS {stamp}"
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4becbafbe9d8_B185_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "SMOOTH_OPERATIONS_BEGIN"

private theorem smooth_directional_derivative
    (f : S4 → ℂ) (V : (q : S4) → TangentSpace (𝓡 4) q)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4))) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q : S4 => mvfderiv (𝓡 4) f q (V q)) := by
  have hMap : ContMDiff (𝓡 4).tangent (𝓘(ℝ, ℂ)).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ, ℂ) f) :=
    hf.contMDiff_tangentMap (m := ∞) (by simp)
  have hSnd : ContMDiff (𝓘(ℝ, ℂ)).tangent 𝓘(ℝ, ℂ) ∞
      (fun v : TangentBundle 𝓘(ℝ, ℂ) ℂ => v.2) :=
    contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)
  exact hSnd.comp (hMap.comp hV)

set_option backward.isDefEq.respectTransparency true in
private theorem smooth_complex_smul_section
    {W : S4 → Type*} [∀ q, AddCommMonoid (W q)] [∀ q, Module ℂ (W q)]
    [∀ q, TopologicalSpace (W q)] [TopologicalSpace (Bundle.TotalSpace TensorModel W)]
    [FiberBundle TensorModel W] [VectorBundle ℂ TensorModel W]
    (f : S4 → ℂ) (s : (q : S4) → W q)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q))) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q ((f • s) q)) := by
  intro q
  let e := trivializationAt TensorModel W q
  let coord (t : (x : S4) → W x) (x : S4) : TensorModel :=
    (e (Bundle.TotalSpace.mk' TensorModel x (t x))).2
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt TensorModel W q
  have hsCoord : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ (coord s) q :=
    (Bundle.contMDiffAt_section (IB := 𝓡 4) (F := TensorModel) (s := s) q).mp (hs q)
  have hPair : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ × TensorModel) ∞ (fun x => (f x, coord s x)) q :=
    hf.contMDiffAt.prodMk_space hsCoord
  have hMul : ContMDiffAt 𝓘(ℝ, ℂ × TensorModel) 𝓘(ℝ, TensorModel) ∞
      (fun v : ℂ × TensorModel => v.1 • v.2) (f q, coord s q) :=
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := TensorModel)).contMDiff.contMDiffAt
  have hProduct : ContMDiffAt (𝓡 4) 𝓘(ℝ, TensorModel) ∞ (fun x => f x • coord s x) q :=
    hMul.comp q hPair
  letI : e.IsLinear ℂ := inferInstanceAs ((trivializationAt TensorModel W q).IsLinear ℂ)
  have hEq : coord (f • s) =ᶠ[𝓝 q] (fun x => f x • coord s x) := by
    filter_upwards [e.open_baseSet.mem_nhds he] with x hx
    exact (e.linear ℂ hx).2 (f x) (s x)
  exact (Bundle.contMDiffAt_section (IB := 𝓡 4) (F := TensorModel) (s := f • s) q).mpr
    (hProduct.congr_of_eventuallyEq hEq)

run_cmd recordBoundary "POINTWISE_ALGEBRA_BEGIN"

private theorem curvature_add_cancel {V : Type*} [AddCommGroup V]
    (xy xy' yx yx' bracket bracket' : V) :
    (xy + xy') - (yx + yx') - (bracket + bracket') =
      (xy - yx - bracket) + (xy' - yx' - bracket') := by
  abel

private theorem curvature_scale_cancel {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f fx fy fxy fyx : ℂ) (s dx dy xy yx bracket : V) :
    ((f • xy + fx • dy) + (fy • dx + fxy • s)) -
      ((f • yx + fy • dx) + (fx • dy + fyx • s)) -
      (f • bracket + (fxy - fyx) • s) = f • (xy - yx - bracket) := by
  simp only [sub_smul, smul_sub]
  abel

run_cmd recordBoundary "PLUS_INPUT_BEGIN"

theorem twistedPlusDifferentialCurvature_section_linear :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p v =
        f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
ContMDiff (𝓡 4) (𝓡 4).tangent ∞
  (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) →
ContMDiff (𝓡 4) (𝓡 4).tangent ∞
  (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) →
∀ (σ τ : (q : S4) → TwistedPlus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ q)) →
∀ (f : S4 → ℂ), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
∀ (p : S4),
let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let R := fun (s : (q : S4) → TwistedPlus E q) =>
  D (fun q : S4 => D s q (Y q)) p (X p) -
  D (fun q : S4 => D s q (X q)) p (Y p) -
  D s p (VectorField.mlieBracket (𝓡 4) X Y p);
R (σ + τ) = R σ + R τ ∧ R (f • σ) = f p • R σ := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  dsimp only
  intro hA hC X Y hX hY σ τ hσ hτ f hf p
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let Smooth (s : (q : S4) → TwistedPlus E q) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q))
  let dir (V : (q : S4) → TangentSpace (𝓡 4) q) (s : (q : S4) → TwistedPlus E q) :
      (q : S4) → TwistedPlus E q := fun q => D s q (V q)
  let deriv (V : (q : S4) → TangentSpace (𝓡 4) q) (g : S4 → ℂ) : S4 → ℂ :=
    fun q => mvfderiv (𝓡 4) g q (V q)
  let bracket := VectorField.mlieBracket (𝓡 4) X Y p
  let R (s : (q : S4) → TwistedPlus E q) :=
    dir X (dir Y s) p - dir Y (dir X s) p - D s p bracket
  have hDiff (s : (q : S4) → TwistedPlus E q) (hs : Smooth s) (q : S4) :
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun x : S4 => Bundle.TotalSpace.mk' TensorModel x (s x)) q :=
    ContMDiff.mdifferentiableAt hs (by simp)
  have hDir (V : (q : S4) → TangentSpace (𝓡 4) q)
      (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4)))
      (s : (q : S4) → TwistedPlus E q) (hs : Smooth s) : Smooth (dir V s) := by
    have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q)) Set.univ := by
      simpa using ContMDiff.contMDiffOn (s := Set.univ) hs
    have hJet := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1 E A hA hC s hsOn)
    exact hJet.clm_bundle_apply hV
  have hAdd (s t : (q : S4) → TwistedPlus E q) (hs : Smooth s) (ht : Smooth t)
      (q : S4) (v : TangentSpace (𝓡 4) q) :
      D (s + t) q v = D s q v + D t q v := by
    have h :
        D (s + t) q = D s q + D t q :=
      S4TwistedCovariantDerivative.tensor_connection_local_laws.1.1 E A
        s t q (hDiff s hs q) (hDiff t ht q)
    exact congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] TwistedPlus E q => L v) h
  have hLeibniz (s : (q : S4) → TwistedPlus E q) (hs : Smooth s)
      (g : S4 → ℂ) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g)
      (q : S4) (v : TangentSpace (𝓡 4) q) :
      D (g • s) q v = g q • D s q v + (mvfderiv (𝓡 4) g q v) • s q :=
    S4TwistedCovariantDerivative.tensor_connection_local_laws.1.2 E A
      s g q (hDiff s hs q) (hg.mdifferentiableAt (by simp)) v
  have hSecondAdd (U V : (q : S4) → TangentSpace (𝓡 4) q)
      (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4))) :
      dir U (dir V (σ + τ)) p = dir U (dir V σ) p + dir U (dir V τ) p := by
    have hInner : dir V (σ + τ) = dir V σ + dir V τ :=
      funext (fun q => hAdd σ τ hσ hτ q (V q))
    rw [hInner]
    exact hAdd (dir V σ) (dir V τ) (hDir V hV σ hσ) (hDir V hV τ hτ) p (U p)
  have hSecondScale (U V : (q : S4) → TangentSpace (𝓡 4) q)
      (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4))) :
      dir U (dir V (f • σ)) p =
        (f p • dir U (dir V σ) p + deriv U f p • dir V σ p) +
        (deriv V f p • dir U σ p + deriv U (deriv V f) p • σ p) := by
    let g := deriv V f
    have hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g := smooth_directional_derivative f V hf hV
    have hInner : dir V (f • σ) = f • dir V σ + g • σ :=
      funext (fun q => hLeibniz σ hσ f hf q (V q))
    have hVσ : Smooth (dir V σ) := hDir V hV σ hσ
    have hFirst : Smooth (f • dir V σ) := smooth_complex_smul_section f (dir V σ) hf hVσ
    have hSecond : Smooth (g • σ) := smooth_complex_smul_section g σ hg hσ
    rw [hInner]
    calc
      _ = dir U (f • dir V σ) p + dir U (g • σ) p :=
        hAdd (f • dir V σ) (g • σ) hFirst hSecond p (U p)
      _ = _ := congrArg₂ (· + ·)
        (hLeibniz (dir V σ) hVσ f hf p (U p)) (hLeibniz σ hσ g hg p (U p))
  change R (σ + τ) = R σ + R τ ∧ R (f • σ) = f p • R σ
  constructor
  · change (dir X (dir Y (σ + τ)) p - dir Y (dir X (σ + τ)) p - D (σ + τ) p bracket) =
      (dir X (dir Y σ) p - dir Y (dir X σ) p - D σ p bracket) +
      (dir X (dir Y τ) p - dir Y (dir X τ) p - D τ p bracket)
    rw [hSecondAdd X Y hY, hSecondAdd Y X hX, hAdd σ τ hσ hτ p bracket]
    exact curvature_add_cancel _ _ _ _ _ _
  · have hBracket : mvfderiv (𝓡 4) f p bracket = deriv X (deriv Y f) p - deriv Y (deriv X f) p :=
      ModelFourLieBracketDifferentiation.mvfderiv_apply_mlieBracket f X Y p
        hf.contMDiffAt hX.contMDiffAt hY.contMDiffAt
    change (dir X (dir Y (f • σ)) p - dir Y (dir X (f • σ)) p - D (f • σ) p bracket) =
      f p • (dir X (dir Y σ) p - dir Y (dir X σ) p - D σ p bracket)
    rw [hSecondScale X Y hY, hSecondScale Y X hX, hLeibniz σ hσ f hf p bracket, hBracket]
    exact curvature_scale_cancel _ _ _ _ _ _ _ _ _ _ _

run_cmd recordBoundary "MINUS_INPUT_BEGIN"

theorem twistedMinusDifferentialCurvature_section_linear :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • t q) p v =
        f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
ContMDiff (𝓡 4) (𝓡 4).tangent ∞
  (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) →
ContMDiff (𝓡 4) (𝓡 4).tangent ∞
  (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) →
∀ (σ τ : (q : S4) → TwistedMinus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ q)) →
∀ (f : S4 → ℂ), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
∀ (p : S4),
let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let R := fun (s : (q : S4) → TwistedMinus E q) =>
  D (fun q : S4 => D s q (Y q)) p (X p) -
  D (fun q : S4 => D s q (X q)) p (Y p) -
  D s p (VectorField.mlieBracket (𝓡 4) X Y p);
R (σ + τ) = R σ + R τ ∧ R (f • σ) = f p • R σ := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  dsimp only
  intro hA hC X Y hX hY σ τ hσ hτ f hf p
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let Smooth (s : (q : S4) → TwistedMinus E q) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q))
  let dir (V : (q : S4) → TangentSpace (𝓡 4) q) (s : (q : S4) → TwistedMinus E q) :
      (q : S4) → TwistedMinus E q := fun q => D s q (V q)
  let deriv (V : (q : S4) → TangentSpace (𝓡 4) q) (g : S4 → ℂ) : S4 → ℂ :=
    fun q => mvfderiv (𝓡 4) g q (V q)
  let bracket := VectorField.mlieBracket (𝓡 4) X Y p
  let R (s : (q : S4) → TwistedMinus E q) :=
    dir X (dir Y s) p - dir Y (dir X s) p - D s p bracket
  have hDiff (s : (q : S4) → TwistedMinus E q) (hs : Smooth s) (q : S4) :
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel))
        (fun x : S4 => Bundle.TotalSpace.mk' TensorModel x (s x)) q :=
    ContMDiff.mdifferentiableAt hs (by simp)
  have hDir (V : (q : S4) → TangentSpace (𝓡 4) q)
      (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4)))
      (s : (q : S4) → TwistedMinus E q) (hs : Smooth s) : Smooth (dir V s) := by
    have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
        (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (s q)) Set.univ := by
      simpa using ContMDiff.contMDiffOn (s := Set.univ) hs
    have hJet := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.2 E A hA hC s hsOn)
    exact hJet.clm_bundle_apply hV
  have hAdd (s t : (q : S4) → TwistedMinus E q) (hs : Smooth s) (ht : Smooth t)
      (q : S4) (v : TangentSpace (𝓡 4) q) :
      D (s + t) q v = D s q v + D t q v := by
    have h :
        D (s + t) q = D s q + D t q :=
      S4TwistedCovariantDerivative.tensor_connection_local_laws.2.1 E A
        s t q (hDiff s hs q) (hDiff t ht q)
    exact congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] TwistedMinus E q => L v) h
  have hLeibniz (s : (q : S4) → TwistedMinus E q) (hs : Smooth s)
      (g : S4 → ℂ) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g)
      (q : S4) (v : TangentSpace (𝓡 4) q) :
      D (g • s) q v = g q • D s q v + (mvfderiv (𝓡 4) g q v) • s q :=
    S4TwistedCovariantDerivative.tensor_connection_local_laws.2.2 E A
      s g q (hDiff s hs q) (hg.mdifferentiableAt (by simp)) v
  have hSecondAdd (U V : (q : S4) → TangentSpace (𝓡 4) q)
      (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4))) :
      dir U (dir V (σ + τ)) p = dir U (dir V σ) p + dir U (dir V τ) p := by
    have hInner : dir V (σ + τ) = dir V σ + dir V τ :=
      funext (fun q => hAdd σ τ hσ hτ q (V q))
    rw [hInner]
    exact hAdd (dir V σ) (dir V τ) (hDir V hV σ hσ) (hDir V hV τ hτ) p (U p)
  have hSecondScale (U V : (q : S4) → TangentSpace (𝓡 4) q)
      (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => (⟨q, V q⟩ : TangentBundle (𝓡 4) S4))) :
      dir U (dir V (f • σ)) p =
        (f p • dir U (dir V σ) p + deriv U f p • dir V σ p) +
        (deriv V f p • dir U σ p + deriv U (deriv V f) p • σ p) := by
    let g := deriv V f
    have hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g := smooth_directional_derivative f V hf hV
    have hInner : dir V (f • σ) = f • dir V σ + g • σ :=
      funext (fun q => hLeibniz σ hσ f hf q (V q))
    have hVσ : Smooth (dir V σ) := hDir V hV σ hσ
    have hFirst : Smooth (f • dir V σ) := smooth_complex_smul_section f (dir V σ) hf hVσ
    have hSecond : Smooth (g • σ) := smooth_complex_smul_section g σ hg hσ
    rw [hInner]
    calc
      _ = dir U (f • dir V σ) p + dir U (g • σ) p :=
        hAdd (f • dir V σ) (g • σ) hFirst hSecond p (U p)
      _ = _ := congrArg₂ (· + ·)
        (hLeibniz (dir V σ) hVσ f hf p (U p)) (hLeibniz σ hσ g hg p (U p))
  change R (σ + τ) = R σ + R τ ∧ R (f • σ) = f p • R σ
  constructor
  · change (dir X (dir Y (σ + τ)) p - dir Y (dir X (σ + τ)) p - D (σ + τ) p bracket) =
      (dir X (dir Y σ) p - dir Y (dir X σ) p - D σ p bracket) +
      (dir X (dir Y τ) p - dir Y (dir X τ) p - D τ p bracket)
    rw [hSecondAdd X Y hY, hSecondAdd Y X hX, hAdd σ τ hσ hτ p bracket]
    exact curvature_add_cancel _ _ _ _ _ _
  · have hBracket : mvfderiv (𝓡 4) f p bracket = deriv X (deriv Y f) p - deriv Y (deriv X f) p :=
      ModelFourLieBracketDifferentiation.mvfderiv_apply_mlieBracket f X Y p
        hf.contMDiffAt hX.contMDiffAt hY.contMDiffAt
    change (dir X (dir Y (f • σ)) p - dir Y (dir X (f • σ)) p - D (f • σ) p bracket) =
      f p • (dir X (dir Y σ) p - dir Y (dir X σ) p - D σ p bracket)
    rw [hSecondScale X Y hY, hSecondScale Y X hX, hLeibniz σ hσ f hf p bracket, hBracket]
    exact curvature_scale_cancel _ _ _ _ _ _ _ _ _ _ _

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedDifferentialCurvatureLinearity

-- Restore the same real fiber dictionaries for appended exact type checks.
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal
