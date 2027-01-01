import KnotHolonomy.ContractRevision20261020.NativeTensorStepAction

/-! Additivity and the scalar Leibniz rule for the SAME original connection
applied to a tensor contraction with one varying actual field slot. Genuine
differentiability is proved for each original contraction before using A. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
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
  (A : CovariantDerivative (𝓡 n) F V)

theorem nativeTensorUpdateContraction_mdifferentiableAt {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (Y : Fin p → VectorField (n := n) (M := M)) (slot : Fin p)
    (Z : VectorField (n := n) (M := M)) (q : M)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hZ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun x => (⟨x, a x (Function.update (fun j => Y j x) slot (Z x))⟩ : TotalSpace F V)) q := by
  classical
  have hfamily : ∀ j : Fin p, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Function.update Y slot Z j x⟩ :
        TotalSpace (Model n) (TangentSpace (𝓡 n)))) q := by
    intro j
    by_cases hj : j = slot
    · subst j
      simpa only [Function.update_self] using hZ
    · simpa only [Function.update_of_ne hj] using hY j
  simpa only [nativeFieldEvaluation_update] using
    smoothTensor_contraction_mdifferentiableAt F a ha q (Function.update Y slot Z) hfamily

/-- Native A-additivity for the actual tensor with one varying field. -/
theorem nativeConnection_tensorSlot_add {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (Y : Fin p → VectorField (n := n) (M := M)) (slot : Fin p)
    (Z W : VectorField (n := n) (M := M)) (q : M) (v : TangentSpace (𝓡 n) q)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hZ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hW : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, W x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    A (fun x => a x (Function.update (fun j => Y j x) slot ((Z + W) x))) q v =
      A (fun x => a x (Function.update (fun j => Y j x) slot (Z x))) q v +
        A (fun x => a x (Function.update (fun j => Y j x) slot (W x))) q v := by
  have h := A.isCovariantDerivativeOnUniv.add
    (nativeTensorUpdateContraction_mdifferentiableAt F a ha Y slot Z q hY hZ)
    (nativeTensorUpdateContraction_mdifferentiableAt F a ha Y slot W q hY hW)
  have hfun : (fun x => a x (Function.update (fun j => Y j x) slot ((Z + W) x))) =
      (fun x => a x (Function.update (fun j => Y j x) slot (Z x))) +
        (fun x => a x (Function.update (fun j => Y j x) slot (W x))) := by
    funext x
    simp only [Pi.add_apply, ContinuousMultilinearMap.map_update_add]
  rw [hfun]
  convert congrArg (fun T : TangentSpace (𝓡 n) q →L[ℝ] V q => T v) h using 1 <;> rfl

/-- Native A-Leibniz for the actual tensor with one varying field. The
scalar derivative term is retained for cancellation against the SAME LC term. -/
theorem nativeConnection_tensorSlot_smul {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (Y : Fin p → VectorField (n := n) (M := M)) (slot : Fin p)
    (Z : VectorField (n := n) (M := M)) (phi : M → ℝ) (q : M)
    (v : TangentSpace (𝓡 n) q)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hZ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi q) :
    A (fun x => a x (Function.update (fun j => Y j x) slot ((phi • Z) x))) q v =
      phi q • A (fun x => a x (Function.update (fun j => Y j x) slot (Z x))) q v +
        mvfderiv (𝓡 n) phi q v • a q (Function.update (fun j => Y j q) slot (Z q)) := by
  have h := A.isCovariantDerivativeOnUniv.leibniz
    (nativeTensorUpdateContraction_mdifferentiableAt F a ha Y slot Z q hY hZ) hphi
  have hfun : (fun x => a x (Function.update (fun j => Y j x) slot ((phi • Z) x))) =
      phi • (fun x => a x (Function.update (fun j => Y j x) slot (Z x))) := by
    funext x
    simp only [Pi.smul_apply', ContinuousMultilinearMap.map_update_smul]
  rw [hfun]
  convert congrArg (fun T : TangentSpace (𝓡 n) q →L[ℝ] V q => T v) h using 1 <;> rfl

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
