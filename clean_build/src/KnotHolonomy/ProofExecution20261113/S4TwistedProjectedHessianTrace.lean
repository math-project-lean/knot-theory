import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff Bundle TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B199:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c8126cefacb4_B199_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B199" then
    IO.FS.withFile "B199_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

namespace KnotHolonomy.ProofExecution20261113.S4TwistedProjectedHessianTrace

open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4TwistedComplexVectorBundle S4TwistedCovariantDerivative
open S4TwistedClifford S4StereographicMetric

private abbrev S4 := S4StereographicMetric.S4

universe u

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

run_cmd recordBoundary "BEGIN"

private abbrev DirectionField := (q : S4) → TangentSpace (𝓡 4) q

private abbrev DirectionDiffAt (p : S4) (X : DirectionField) : Prop :=
  MDifferentiableAt (𝓡 4) (𝓡 4).tangent
    (fun q : S4 => Bundle.TotalSpace.mk' E4 q (X q)) p

section Hessian

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {W : S4 → Type*} [TopologicalSpace (Bundle.TotalSpace F W)]
  [∀ q, AddCommGroup (W q)] [∀ q, Module ℝ (W q)]
  [∀ q, TopologicalSpace (W q)] [∀ q, IsTopologicalAddGroup (W q)]
  [∀ q, ContinuousSMul ℝ (W q)] [FiberBundle F W] [VectorBundle ℝ F W]

private def hessianExpression (D : CovariantDerivative (𝓡 4) F W)
    (σ : (q : S4) → W q) (p : S4) (X Y : DirectionField) : W p :=
  D (fun q => D σ q (Y q)) p (X p) -
    D σ p (S4NativeProjectedConnection.projectedConnection Y p (X p))

private theorem hessian_left_tensorial (D : CovariantDerivative (𝓡 4) F W)
    (σ : (q : S4) → W q) (p : S4) (Y : DirectionField) :
    TensorialAt (𝓡 4) E4 (fun X => hessianExpression D σ p X Y) p := by
  let C : TangentSpace (𝓡 4) p →L[ℝ] W p :=
    D (fun q => D σ q (Y q)) p -
      (D σ p).comp (S4NativeProjectedConnection.projectedConnection Y p)
  change TensorialAt (𝓡 4) E4 (fun (X : DirectionField) => C (X p)) p
  constructor
  · intro f X _ _
    exact C.map_smul (f p) (X p)
  · intro X Z _ _
    exact C.map_add (X p) (Z p)

run_cmd recordBoundary "FIRST_SLOT_DONE"

private theorem hessian_right_tensorial (D : CovariantDerivative (𝓡 4) F W)
    (σ : (q : S4) → W q) (p : S4)
    (hDσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4 →L[ℝ] F))
      (fun q : S4 => Bundle.TotalSpace.mk' (E4 →L[ℝ] F) q (D σ q)) p)
    (X : DirectionField) :
    TensorialAt (𝓡 4) E4 (hessianExpression D σ p X) p := by
  let v := X p
  let L := S4NativeProjectedConnection.projectedConnection
  let J := D σ p
  let eval (Y : DirectionField) (q : S4) : W q := D σ q (Y q)
  have hEval (Y : DirectionField) (hY : DirectionDiffAt p Y) :
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F))
        (fun q => Bundle.TotalSpace.mk' F q (eval Y q)) p :=
    hDσ.clm_bundle_apply hY
  constructor
  · intro f Y hf hY
    have he : eval (f • Y) = f • eval Y :=
      funext (fun q => (D σ q).map_smul (f q) (Y q))
    have hD : D (f • eval Y) p v =
        f p • D (eval Y) p v + mvfderiv (𝓡 4) f p v • eval Y p :=
      congrArg (fun B : TangentSpace (𝓡 4) p →L[ℝ] W p => B v)
        (D.isCovariantDerivativeOnUniv.leibniz (hEval Y hY) hf (Set.mem_univ p))
    have hL : L (f • Y) p v = f p • L Y p v + mvfderiv (𝓡 4) f p v • Y p :=
      congrArg (fun B : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p => B v)
        (L.isCovariantDerivativeOnUniv.leibniz hY hf (Set.mem_univ p))
    have hJL : J (L (f • Y) p v) =
        f p • J (L Y p v) + mvfderiv (𝓡 4) f p v • eval Y p := by
      rw [hL, map_add, map_smul, map_smul] <;> rfl
    change D (eval (f • Y)) p v - J (L (f • Y) p v) =
      f p • (D (eval Y) p v - J (L Y p v))
    rw [he, hD, hJL, add_sub_add_right_eq_sub, smul_sub]
  · intro Y Z hY hZ
    have he : eval (Y + Z) = eval Y + eval Z :=
      funext (fun q => (D σ q).map_add (Y q) (Z q))
    have hD : D (eval Y + eval Z) p v = D (eval Y) p v + D (eval Z) p v :=
      congrArg (fun B : TangentSpace (𝓡 4) p →L[ℝ] W p => B v)
        (D.isCovariantDerivativeOnUniv.add (hEval Y hY) (hEval Z hZ) (Set.mem_univ p))
    have hL : L (Y + Z) p v = L Y p v + L Z p v :=
      congrArg (fun B : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p => B v)
        (L.isCovariantDerivativeOnUniv.add hY hZ (Set.mem_univ p))
    have hJL : J (L (Y + Z) p v) = J (L Y p v) + J (L Z p v) := by
      rw [hL, map_add]
    change D (eval (Y + Z)) p v - J (L (Y + Z) p v) =
      (D (eval Y) p v - J (L Y p v)) + (D (eval Z) p v - J (L Z p v))
    rw [he, hD, hJL, add_sub_add_comm]

run_cmd recordBoundary "SECOND_SLOT_LEIBNIZ_DONE"

private theorem hessian_exists (D : CovariantDerivative (𝓡 4) F W)
    (σ : (q : S4) → W q) (p : S4)
    (hDσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4 →L[ℝ] F))
      (fun q : S4 => Bundle.TotalSpace.mk' (E4 →L[ℝ] F) q (D σ q)) p) :
    ∃ H : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] W p,
      (∀ (v z : TangentSpace (𝓡 4) p),
        H v z = hessianExpression D σ p (FiberBundle.extend E4 v) (FiberBundle.extend E4 z)) ∧
      (∀ X Y : DirectionField, DirectionDiffAt p X → DirectionDiffAt p Y →
        H (X p) (Y p) = hessianExpression D σ p X Y) := by
  let Φ := hessianExpression D σ p
  have h₁ (Y : DirectionField) (_ : DirectionDiffAt p Y) :
      TensorialAt (𝓡 4) E4 (fun X => Φ X Y) p :=
    hessian_left_tensorial D σ p Y
  have h₂ (X : DirectionField) (_ : DirectionDiffAt p X) :
      TensorialAt (𝓡 4) E4 (Φ X) p :=
    hessian_right_tensorial D σ p hDσ X
  refine ⟨TensorialAt.mkHom₂ Φ p h₁ h₂, ?_, ?_⟩
  · intro v z
    exact TensorialAt.mkHom₂_apply_eq_extend h₁ h₂ v z
  · intro X Y hX hY
    exact TensorialAt.mkHom₂_apply h₁ h₂ hX hY

end Hessian

run_cmd recordBoundary "LITERAL_HESSIAN_LIFTS_DONE"

-- Expand the first slot in an arbitrary basis and use the vector Parseval identity in the second.
private theorem bilinear_trace_of_resolution
    {ι κ V R : Type*} [Fintype ι] [Fintype κ]
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace R] [AddCommGroup R] [Module ℝ R]
    [IsTopologicalAddGroup R] [ContinuousSMul ℝ R]
    (H : V →L[ℝ] V →L[ℝ] R) (a : κ → V) (b : Basis ι ℝ V)
    (hResolution : ∀ j, (∑ i, b.repr (a i) j • a i) = b j) :
    (∑ i, H (a i) (a i)) = ∑ j, H (b j) (b j) := by
  classical
  calc
    (∑ i, H (a i) (a i)) = ∑ i, ∑ j, b.repr (a i) j • H (b j) (a i) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg (fun v : V => H v (a i)) (b.sum_repr (a i))
      simpa only [map_sum, map_smul, sum_apply, smul_apply] using h.symm
    _ = ∑ j, ∑ i, b.repr (a i) j • H (b j) (a i) := Finset.sum_comm
    _ = ∑ j, H (b j) (b j) := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [map_sum, map_smul] using
        congrArg (fun v : V => H (b j) v) (hResolution j)

run_cmd recordBoundary "BILINEAR_TRACE_ALGEBRA_DONE"

private def roundCovector (p : S4) (v : TangentSpace (𝓡 4) p) :
    TangentSpace (𝓡 4) p →ₗ[ℝ] ℝ :=
  let a : TangentSpace (𝓡 4) p →ₗ[ℝ] E5 :=
    (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).toLinearMap
  (innerSL ℝ (a v)).toLinearMap.comp a

private theorem roundCovector_apply (p : S4) (v w : TangentSpace (𝓡 4) p) :
    roundCovector p v w = S4StereographicMetric.roundInner p v w :=
  rfl

private theorem roundInner_comm (p : S4) (v w : TangentSpace (𝓡 4) p) :
    S4StereographicMetric.roundInner p v w = S4StereographicMetric.roundInner p w v := by
  unfold S4StereographicMetric.roundInner
  exact real_inner_comm _ _

private theorem round_basis_coordinates (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace (𝓡 4) p) (j : Fin 4) :
    b.repr v j = S4StereographicMetric.roundInner p (b j) v := by
  calc
    b.repr v j = ∑ k, b.repr v k • roundCovector p (b j) (b k) := by
      simp only [roundCovector_apply, hb, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    _ = roundCovector p (b j) v := by
      simpa only [map_sum, map_smul] using
        congrArg (fun w : TangentSpace (𝓡 4) p => roundCovector p (b j) w) (b.sum_repr v)
    _ = _ := roundCovector_apply p (b j) v

private def projectedDirection (i : Fin 5) (q : S4) : TangentSpace (𝓡 4) q :=
  S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ))

private theorem projectedDirectionDiffAt (i : Fin 5) (p : S4) :
    DirectionDiffAt p (projectedDirection i) :=
  (S4TwistedDiracSmooth.projected_constant_field_smooth
    (EuclideanSpace.single i (1 : ℝ))).contMDiffAt.mdifferentiableAt (by simp)

private theorem projected_basis_resolution (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (j : Fin 4) :
    (∑ i : Fin 5, b.repr (projectedDirection i p) j • projectedDirection i p) = b j := by
  have hCoord (i : Fin 5) : b.repr (projectedDirection i p) j =
      S4StereographicMetric.roundInner p (projectedDirection i p) (b j) :=
    (round_basis_coordinates p b hb (projectedDirection i p) j).trans
      (roundInner_comm p (b j) (projectedDirection i p))
  simp_rw [hCoord]
  exact (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 (b j)

run_cmd recordBoundary "PROJECTED_BASIS_RESOLUTION_DONE"

run_cmd recordBoundary "PLUS_WHOLE_BEGIN"

theorem twistedPlusHessian_tensor_and_trace :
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
∀ (σ : (q : S4) → TwistedPlus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
∀ (p : S4),
let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let L := S4NativeProjectedConnection.projectedConnection;
let Φ := fun (X Y : (q : S4) → TangentSpace (𝓡 4) q) =>
  D (fun q : S4 => D σ q (Y q)) p (X p) - D σ p (L Y p (X p));
let P := fun (i : Fin 5) (q : S4) => S4NativeProjectedConnection.tangentProjection q
  (EuclideanSpace.single i (1 : ℝ));
∃ H : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p,
  (∀ (v z : TangentSpace (𝓡 4) p),
    H v z = Φ (FiberBundle.extend S4StereographicMetric.E4 v) (FiberBundle.extend S4StereographicMetric.E4 z)) ∧
  (∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
    MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) p →
    MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) p →
    H (X p) (Y p) = Φ X Y) ∧
  (∀ (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
    (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
    (∑ i : Fin 5, Φ (P i) (P i)) = ∑ j : Fin 4, H (b j) (b j)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC σ hσ p
  let D := tensorConnectionPlus E A
  let Φ := hessianExpression D σ p
  let P := projectedDirection
  have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ := by
    simpa using hσ.contMDiffOn
  have hDσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4 →L[ℝ] TensorModel))
      (fun q : S4 => Bundle.TotalSpace.mk' (E4 →L[ℝ] TensorModel) q (D σ q)) p := by
    have hSmooth := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1
        E A hA hC σ hσOn)
    exact hSmooth.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨H, hExtend, hAt⟩ := hessian_exists D σ p hDσ
  refine ⟨H, hExtend, hAt, ?_⟩
  intro b hb
  calc
    (∑ i : Fin 5, Φ (P i) (P i)) = ∑ i : Fin 5, H (P i p) (P i p) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := projectedDirectionDiffAt i p
      exact (hAt (P i) (P i) hi hi).symm
    _ = ∑ j : Fin 4, H (b j) (b j) :=
      bilinear_trace_of_resolution H (fun i : Fin 5 => P i p) b
        (projected_basis_resolution p b hb)

run_cmd recordBoundary "PLUS_WHOLE_DONE"

run_cmd recordBoundary "MINUS_WHOLE_BEGIN"

theorem twistedMinusHessian_tensor_and_trace :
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
∀ (σ : (q : S4) → TwistedMinus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
  (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
∀ (p : S4),
let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let L := S4NativeProjectedConnection.projectedConnection;
let Φ := fun (X Y : (q : S4) → TangentSpace (𝓡 4) q) =>
  D (fun q : S4 => D σ q (Y q)) p (X p) - D σ p (L Y p (X p));
let P := fun (i : Fin 5) (q : S4) => S4NativeProjectedConnection.tangentProjection q
  (EuclideanSpace.single i (1 : ℝ));
∃ H : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p,
  (∀ (v z : TangentSpace (𝓡 4) p),
    H v z = Φ (FiberBundle.extend S4StereographicMetric.E4 v) (FiberBundle.extend S4StereographicMetric.E4 z)) ∧
  (∀ (X Y : (q : S4) → TangentSpace (𝓡 4) q),
    MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4)) p →
    MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4)) p →
    H (X p) (Y p) = Φ X Y) ∧
  (∀ (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
    (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
    (∑ i : Fin 5, Φ (P i) (P i)) = ∑ j : Fin 4, H (b j) (b j)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC σ hσ p
  let D := tensorConnectionMinus E A
  let Φ := hessianExpression D σ p
  let P := projectedDirection
  have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
      (fun q => Bundle.TotalSpace.mk' TensorModel q (σ q)) Set.univ := by
    simpa using hσ.contMDiffOn
  have hDσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4 →L[ℝ] TensorModel))
      (fun q : S4 => Bundle.TotalSpace.mk' (E4 →L[ℝ] TensorModel) q (D σ q)) p := by
    have hSmooth := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.2
        E A hA hC σ hσOn)
    exact hSmooth.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨H, hExtend, hAt⟩ := hessian_exists D σ p hDσ
  refine ⟨H, hExtend, hAt, ?_⟩
  intro b hb
  calc
    (∑ i : Fin 5, Φ (P i) (P i)) = ∑ i : Fin 5, H (P i p) (P i p) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := projectedDirectionDiffAt i p
      exact (hAt (P i) (P i) hi hi).symm
    _ = ∑ j : Fin 4, H (b j) (b j) :=
      bilinear_trace_of_resolution H (fun i : Fin 5 => P i p) b
        (projected_basis_resolution p b hb)

run_cmd recordBoundary "MINUS_WHOLE_DONE"

end KnotHolonomy.ProofExecution20261113.S4TwistedProjectedHessianTrace

-- Keep the exact B159 dictionaries for the generated whole-type checks.
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

run_cmd recordBoundary "EXPECTED_DICTIONARIES_READY"

run_cmd recordBoundary "SOURCE_EOF"
