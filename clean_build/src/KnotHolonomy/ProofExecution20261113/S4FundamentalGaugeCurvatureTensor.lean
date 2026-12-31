import KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCoordinateCurvature
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

noncomputable section
open Set Function Filter Bundle Manifold
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise Bundle

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B202:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2164c1c15b60_B202_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B202" then
    IO.FS.withFile "B202_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

namespace KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCurvatureTensor

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev DirectionField := (q : S4) → TangentSpace (𝓡 4) q
private abbrev DirectionDiffAt (p : S4) (X : DirectionField) : Prop :=
  MDifferentiableAt (𝓡 4) (𝓡 4).tangent
    (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) p
private abbrev Gamma := (q : S4) → TangentSpace (𝓡 4) q →ₗ[ℝ] Mat2

run_cmd recordBoundary "BEGIN"

-- Each entry is a composition of the actual connection evaluation and chart coordinates.
private def gammaLinear (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (a : S4) : Gamma :=
  fun p =>
    let chart := S4LocalTwistedCharts.fundamentalChart E a
    let entry (i j : Fin 2) : TangentSpace (𝓡 4) p →L[ℝ] ℂ :=
      ((EuclideanSpace.proj i : ASDSectors.SU2Model →L[ℂ] ℂ).restrictScalars ℝ).comp
        (((chart.continuousLinearMapAt ℂ p).restrictScalars ℝ).comp
          (A (fun q : S4 => chart.symmL ℂ q ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) p))
    { toFun := S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
      map_add' := by
        intro v w
        apply Matrix.ext
        intro i j
        change entry i j (v + w) = entry i j v + entry i j w
        exact (entry i j).map_add v w
      map_smul' := by
        intro r v
        apply Matrix.ext
        intro i j
        change entry i j (r • v) = r • entry i j v
        exact (entry i j).map_smul r v }

private def gammaAlong (G : Gamma) (X : DirectionField) (q : S4) : Mat2 :=
  G q (X q)

run_cmd recordBoundary "GAMMA_REAL_LINEAR_DONE"

private theorem fundamental_gamma_along_mdiff (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (X : DirectionField) (hX : DirectionDiffAt p X) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat2) (gammaAlong (gammaLinear E A a) X) p := by
  let chart := S4LocalTwistedCharts.fundamentalChart E a
  let proj := fun t : TangentBundle (𝓡 4) S4 => t.proj
  let lift := fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)
  have hproj : Continuous proj :=
    FiberBundle.continuous_proj (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
      (TangentSpace (𝓡 4) : S4 → Type)
  have hopen : IsOpen (proj ⁻¹' chart.baseSet) := chart.open_baseSet.preimage hproj
  have hmem : lift p ∈ proj ⁻¹' chart.baseSet := hp
  have hGamma := (S4FundamentalConnectionCoordinates.fundamental_gamma_smooth E A hA a
    (lift p) hmem).contMDiffAt (hopen.mem_nhds hmem)
  exact (hGamma.mdifferentiableAt (by simp)).comp p hX

run_cmd recordBoundary "GAMMA_LOCAL_DIFFERENTIABLE_DONE"

private def cartan (G : Gamma) (p : S4) (X Y : DirectionField) : Mat2 :=
  mvfderiv (𝓡 4) (gammaAlong G Y) p (X p) -
    mvfderiv (𝓡 4) (gammaAlong G X) p (Y p) -
    G p (_root_.VectorField.mlieBracket (𝓡 4) X Y p) +
    gammaAlong G X p * gammaAlong G Y p -
    gammaAlong G Y p * gammaAlong G X p

-- The derivative of the scalar in the first term equals the bracket correction.
private theorem cartan_tensorial_right (G : Gamma) (p : S4)
    (hG : ∀ Y : DirectionField, DirectionDiffAt p Y →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat2) (gammaAlong G Y) p)
    (X : DirectionField) :
    TensorialAt (𝓡 4) E4 (cartan G p X) p := by
  constructor
  · intro f Y hf hY
    have hγ : gammaAlong G (f • Y) = f • gammaAlong G Y :=
      funext (fun q => (G q).map_smul (f q) (Y q))
    have hDerivative : mvfderiv (𝓡 4) (f • gammaAlong G Y) p (X p) =
        f p • mvfderiv (𝓡 4) (gammaAlong G Y) p (X p) +
          mvfderiv (𝓡 4) f p (X p) • gammaAlong G Y p :=
      congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] Mat2 => L (X p))
        (mvfderiv_smul (I := 𝓡 4) hf (hG Y hY))
    have hBracket : _root_.VectorField.mlieBracket (𝓡 4) X (f • Y) p =
        mvfderiv (𝓡 4) f p (X p) • Y p +
          f p • _root_.VectorField.mlieBracket (𝓡 4) X Y p :=
      _root_.VectorField.mlieBracket_smul_right hf hY
    simp only [cartan, hγ, hDerivative, hBracket, Pi.smul_apply', map_smul, map_add,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]
    change
      (f p • mvfderiv (𝓡 4) (gammaAlong G Y) p (X p) +
          mvfderiv (𝓡 4) f p (X p) • gammaAlong G Y p) -
        f p • mvfderiv (𝓡 4) (gammaAlong G X) p (Y p) -
        (mvfderiv (𝓡 4) f p (X p) • gammaAlong G Y p +
          f p • G p (_root_.VectorField.mlieBracket (𝓡 4) X Y p)) +
        f p • (gammaAlong G X p * gammaAlong G Y p) -
        f p • (gammaAlong G Y p * gammaAlong G X p) = _
    abel
  · intro Y Z hY hZ
    have hγ : gammaAlong G (Y + Z) = gammaAlong G Y + gammaAlong G Z :=
      funext (fun q => (G q).map_add (Y q) (Z q))
    have hDerivative : mvfderiv (𝓡 4) (gammaAlong G Y + gammaAlong G Z) p (X p) =
        mvfderiv (𝓡 4) (gammaAlong G Y) p (X p) +
          mvfderiv (𝓡 4) (gammaAlong G Z) p (X p) :=
      congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] Mat2 => L (X p))
        (mvfderiv_add (I := 𝓡 4) (hG Y hY) (hG Z hZ))
    have hBracket : _root_.VectorField.mlieBracket (𝓡 4) X (Y + Z) p =
        _root_.VectorField.mlieBracket (𝓡 4) X Y p +
          _root_.VectorField.mlieBracket (𝓡 4) X Z p :=
      _root_.VectorField.mlieBracket_add_right hY hZ
    simp only [cartan, hγ, hDerivative, hBracket, Pi.add_apply, map_add,
      Matrix.mul_add, Matrix.add_mul]
    abel

run_cmd recordBoundary "RIGHT_SLOT_LEIBNIZ_DONE"

private theorem cartan_swap (G : Gamma) (p : S4) (X Y : DirectionField) :
    cartan G p X Y = -cartan G p Y X := by
  have h : _root_.VectorField.mlieBracket (𝓡 4) X Y p =
      -_root_.VectorField.mlieBracket (𝓡 4) Y X p :=
    _root_.VectorField.mlieBracket_swap_apply
  simp only [cartan, h, map_neg]
  abel

private theorem cartan_self (G : Gamma) (p : S4) (X : DirectionField) :
    cartan G p X X = 0 := by
  simp [cartan, _root_.VectorField.mlieBracket_self]

private theorem cartan_tensorial_left (G : Gamma) (p : S4)
    (hG : ∀ Y : DirectionField, DirectionDiffAt p Y →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat2) (gammaAlong G Y) p)
    (Y : DirectionField) :
    TensorialAt (𝓡 4) E4 (fun X => cartan G p X Y) p := by
  have h := cartan_tensorial_right G p hG Y
  constructor
  · intro f X hf hX
    calc
      cartan G p (f • X) Y = -cartan G p Y (f • X) := cartan_swap G p (f • X) Y
      _ = f p • (-cartan G p Y X) := by rw [h.smul hf hX, smul_neg]
      _ = f p • cartan G p X Y := congrArg (fun m : Mat2 => f p • m) (cartan_swap G p X Y).symm
  · intro X Z hX hZ
    calc
      cartan G p (X + Z) Y = -cartan G p Y (X + Z) := cartan_swap G p (X + Z) Y
      _ = -cartan G p Y X + -cartan G p Y Z := by rw [h.add hX hZ, neg_add]
      _ = cartan G p X Y + cartan G p Z Y :=
        congrArg₂ (· + ·) (cartan_swap G p X Y).symm (cartan_swap G p Z Y).symm

run_cmd recordBoundary "LEFT_SLOT_AND_ALTERNATION_DONE"

private theorem cartan_tensor_lift (G : Gamma) (p : S4)
    (hG : ∀ Y : DirectionField, DirectionDiffAt p Y →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat2) (gammaAlong G Y) p) :
    ∃ F : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] Mat2,
      (∀ v w : TangentSpace (𝓡 4) p,
        F v w = cartan G p (FiberBundle.extend E4 v) (FiberBundle.extend E4 w)) ∧
      (∀ v : TangentSpace (𝓡 4) p, F v v = 0) ∧
      (∀ X Y : DirectionField, DirectionDiffAt p X → DirectionDiffAt p Y →
        F (X p) (Y p) = cartan G p X Y) := by
  have h₁ (Y : DirectionField) (_ : DirectionDiffAt p Y) :
      TensorialAt (𝓡 4) E4 (fun X => cartan G p X Y) p :=
    cartan_tensorial_left G p hG Y
  have h₂ (X : DirectionField) (_ : DirectionDiffAt p X) :
      TensorialAt (𝓡 4) E4 (cartan G p X) p :=
    cartan_tensorial_right G p hG X
  let F := TensorialAt.mkHom₂ (cartan G p) p h₁ h₂
  have hLift (v w : TangentSpace (𝓡 4) p) :
      F v w = cartan G p (FiberBundle.extend E4 v) (FiberBundle.extend E4 w) :=
    TensorialAt.mkHom₂_apply_eq_extend h₁ h₂ v w
  refine ⟨F, hLift, ?_, ?_⟩
  · intro v
    exact (hLift v v).trans (cartan_self G p (FiberBundle.extend E4 v))
  · intro X Y hX hY
    exact TensorialAt.mkHom₂_apply h₁ h₂ hX hY

run_cmd recordBoundary "LITERAL_TENSOR_LIFT_DONE"

run_cmd recordBoundary "WHOLE_ACTION_BEGIN"

theorem fundamental_gauge_curvature_tensor_and_action :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
  (a p : S4StereographicMetric.S4)
  (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
let chart := S4LocalTwistedCharts.fundamentalChart E a;
let γ := fun (X : (q : S4StereographicMetric.S4) → TangentSpace (𝓡 4) q)
  (q : S4StereographicMetric.S4) => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X q);
let Φ := fun (X Y : (q : S4StereographicMetric.S4) → TangentSpace (𝓡 4) q) =>
  mvfderiv (𝓡 4) (γ Y) p (X p) - mvfderiv (𝓡 4) (γ X) p (Y p) -
  S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
    (_root_.VectorField.mlieBracket (𝓡 4) X Y p) +
  γ X p * γ Y p - γ Y p * γ X p;
∃ F : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
  (∀ v w : TangentSpace (𝓡 4) p,
    F v w = Φ (FiberBundle.extend S4StereographicMetric.E4 v)
              (FiberBundle.extend S4StereographicMetric.E4 w)) ∧
  (∀ v : TangentSpace (𝓡 4) p, F v v = 0) ∧
  (∀ (X Y : (q : S4StereographicMetric.S4) → TangentSpace (𝓡 4) q),
    MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4StereographicMetric.S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4StereographicMetric.S4)) p →
    MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4StereographicMetric.S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4StereographicMetric.S4)) p →
    F (X p) (Y p) = Φ X Y) ∧
  (∀ (X Y : S4NativeGlobalCurvature.SmoothField)
    (σ : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q)) →
    let bracket := _root_.VectorField.mlieBracket (𝓡 4)
      (fun q : S4StereographicMetric.S4 => X q) (fun q : S4StereographicMetric.S4 => Y q) p;
    chart.continuousLinearMapAt ℂ p
      (A (fun q => A σ q (Y q)) p (X p) -
        A (fun q => A σ q (X q)) p (Y p) - A σ p bracket) =
      S4NativeSpinBundles.matrixActionComplex (F (X p) (Y p))
        (chart.continuousLinearMapAt ℂ p (σ p))) := by
  intro E A hA hC a p hp chart γ Φ
  let G := gammaLinear E A a
  have hG (X : DirectionField) (hX : DirectionDiffAt p X) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat2) (gammaAlong G X) p :=
    fundamental_gamma_along_mdiff E A hA a p hp X hX
  obtain ⟨F, hLift, hAlt, hLocal⟩ := cartan_tensor_lift G p hG
  refine ⟨F, hLift, hAlt, hLocal, ?_⟩
  intro X Y σ hσ bracket
  let U : DirectionField := fun q => X q
  let V : DirectionField := fun q => Y q
  have hU : DirectionDiffAt p U := X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hV : DirectionDiffAt p V := Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hAction := S4FundamentalGaugeCoordinateCurvature.fundamental_gauge_cartan_coordinate
    E A hA hC a p hp X Y σ hσ
  have hF : F (X p) (Y p) = cartan G p U V := hLocal U V hU hV
  rw [hF]
  exact hAction

run_cmd recordBoundary "WHOLE_ACTION_DONE"

end KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCurvatureTensor

run_cmd recordBoundary "SOURCE_EOF"
