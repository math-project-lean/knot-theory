import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeDifferentiableContractions
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! The Cartan covariant exterior expression of an ORIGINAL one-form is
tensorial in its actual vector fields. This prepares equality with the original
antisymmetrized native first jet and native curvature variation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- The actual rank-one multilinear tensor evaluated as a continuous linear map. -/
def oneFormLinear (a : Tensor (n := n) (V := V) 1) (q : M) :
    TangentSpace (𝓡 n) q →L[ℝ] V q :=
  (a q).toContinuousLinearMap (fun _ => 0) 0

theorem oneFormLinear_apply (a : Tensor (n := n) (V := V) 1)
    (q : M) (v : TangentSpace (𝓡 n) q) :
    oneFormLinear a q v = a q (fun _ => v) := by
  change a q (Function.update (fun _ : Fin 1 => (0 : TangentSpace (𝓡 n) q)) 0 v) = _
  have h : Function.update (fun _ : Fin 1 => (0 : TangentSpace (𝓡 n) q)) 0 v =
      (fun _ => v) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  rw [h]

theorem oneFormContraction_mdifferentiableAt
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a)
    (X : VectorField (n := n) (M := M)) (q : M)
    (hX : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun x => (⟨x, oneFormLinear a x (X x)⟩ : TotalSpace F V)) q := by
  simpa only [oneFormLinear_apply] using
    smoothTensor_contraction_mdifferentiableAt F a ha q (fun _ : Fin 1 => X) (fun _ => hX)

variable (A : CovariantDerivative (𝓡 n) F V)

/-- Genuine Cartan exterior expression, on the same tensor and native connection. -/
def cartanDerivativeAction (a : Tensor (n := n) (V := V) 1)
    (X Y : VectorField (n := n) (M := M)) (q : M) : V q :=
  A (fun x => oneFormLinear a x (Y x)) q (X q) -
    A (fun x => oneFormLinear a x (X x)) q (Y q) -
      oneFormLinear a q (_root_.VectorField.mlieBracket (𝓡 n) X Y q)

theorem connection_contraction_smul
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a)
    (phi : M → ℝ) (X : VectorField (n := n) (M := M))
    (q : M) (Z : TangentSpace (𝓡 n) q)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi q)
    (hX : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    A (fun x => oneFormLinear a x (phi x • X x)) q Z =
      phi q • A (fun x => oneFormLinear a x (X x)) q Z +
        mvfderiv (𝓡 n) phi q Z • oneFormLinear a q (X q) := by
  have hσ := oneFormContraction_mdifferentiableAt F a ha X q hX
  have h := A.isCovariantDerivativeOnUniv.leibniz hσ hphi
  have hfun : (fun x => oneFormLinear a x (phi x • X x)) =
      phi • (fun x => oneFormLinear a x (X x)) := by
    funext x
    exact (oneFormLinear a x).map_smul (phi x) (X x)
  rw [hfun]
  convert congrArg (fun L : TangentSpace (𝓡 n) q →L[ℝ] V q => L Z) h using 1 <;> rfl

theorem connection_contraction_add
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a)
    (X Y : VectorField (n := n) (M := M)) (q : M) (Z : TangentSpace (𝓡 n) q)
    (hX : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    A (fun x => oneFormLinear a x (X x + Y x)) q Z =
      A (fun x => oneFormLinear a x (X x)) q Z +
        A (fun x => oneFormLinear a x (Y x)) q Z := by
  have h := A.isCovariantDerivativeOnUniv.add
    (oneFormContraction_mdifferentiableAt F a ha X q hX)
    (oneFormContraction_mdifferentiableAt F a ha Y q hY)
  have hfun : (fun x => oneFormLinear a x (X x + Y x)) =
      (fun x => oneFormLinear a x (X x)) + (fun x => oneFormLinear a x (Y x)) := by
    funext x
    exact (oneFormLinear a x).map_add (X x) (Y x)
  rw [hfun]
  convert congrArg (fun L : TangentSpace (𝓡 n) q →L[ℝ] V q => L Z) h using 1 <;> rfl

theorem cartanDerivativeAction_swap (a : Tensor (n := n) (V := V) 1)
    (X Y : VectorField (n := n) (M := M)) (q : M) :
    cartanDerivativeAction F A a X Y q = - cartanDerivativeAction F A a Y X q := by
  unfold cartanDerivativeAction
  rw [_root_.VectorField.mlieBracket_swap_apply (I := 𝓡 n) (V := X) (W := Y)]
  simp only [map_neg]
  abel

/-- Every derivative of the scalar coefficient cancels against the actual
Lie-bracket correction, proving native tensoriality in the first argument. -/
theorem cartanDerivativeAction_tensorial_left
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a)
    (Y : VectorField (n := n) (M := M)) (q : M) :
    TensorialAt (𝓡 n) (Model n) (fun X => cartanDerivativeAction F A a X Y q) q := by
  constructor
  · intro phi X hphi hX
    simp only [cartanDerivativeAction]
    rw [_root_.VectorField.mlieBracket_smul_left hphi hX]
    simp only [Pi.smul_apply', Pi.smul_apply]
    rw [connection_contraction_smul F A a ha phi X q (Y q) hphi hX]
    simp only [map_add, map_smul]
    module
  · intro X Z hX hZ
    simp only [cartanDerivativeAction]
    rw [_root_.VectorField.mlieBracket_add_left hX hZ]
    try simp only [Pi.add_apply]
    rw [connection_contraction_add F A a ha X Z q (Y q) hX hZ]
    simp only [map_add]
    abel

theorem cartanDerivativeAction_tensorial_right
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a)
    (X : VectorField (n := n) (M := M)) (q : M) :
    TensorialAt (𝓡 n) (Model n) (fun Y => cartanDerivativeAction F A a X Y q) q := by
  constructor
  · intro phi Y hphi hY
    rw [cartanDerivativeAction_swap F A a X (phi • Y) q,
      (cartanDerivativeAction_tensorial_left F A a ha X q).smul hphi hY,
      cartanDerivativeAction_swap F A a X Y q]
    module
  · intro Y Z hY hZ
    rw [cartanDerivativeAction_swap F A a X (Y + Z) q,
      (cartanDerivativeAction_tensorial_left F A a ha X q).add hY hZ,
      cartanDerivativeAction_swap F A a X Y q,
      cartanDerivativeAction_swap F A a X Z q]
    abel

/-- The Cartan expression on any differentiable fields equals its value on
the ORIGINAL native local extensions of those very point values. -/
theorem cartanDerivativeAction_eq_native_extensions
    (a : Tensor (n := n) (V := V) 1) (ha : SmoothTensor F a)
    (X Y : VectorField (n := n) (M := M)) (q : M)
    (hX : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    cartanDerivativeAction F A a X Y q =
      cartanDerivativeAction F A a
        (FiberBundle.extend (Model n) (X q)) (FiberBundle.extend (Model n) (Y q)) q := by
  have h1 := (cartanDerivativeAction_tensorial_left F A a ha Y q).pointwise hX
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) (X q)) (by simp)
  have h2 := (cartanDerivativeAction_tensorial_right F A a ha
      (FiberBundle.extend (Model n) (X q)) q).pointwise hY
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) (Y q)) (by simp)
  exact h1.trans h2

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
